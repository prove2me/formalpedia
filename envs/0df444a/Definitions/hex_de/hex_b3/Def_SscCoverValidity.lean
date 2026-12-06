-- Prove2me | Definitions.hex_de.hex_b3.Def_SscCoverValidity
-- name    : SscCoverValidity
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:33:24.712253+00:00
-- url     : https://prove2.me/theorems/deb385af-33e2-5dac-851e-ae37144221d5
-- title:
--   Validity of Set Cover quotas
-- statement:
--   Compare selected block sizes with capacities and test every column total.

import Definitions.hex_44.hex_48.Def_SscCoverCapacity
import Definitions.hex_fb.hex_cc.Def_SscCoverBuild
import Definitions.hex_81.hex_af.Def_SscGridScale

namespace Ssc.CoverValidity

open D1 WordCode WordFunction SetMask Segments CoverFields CoverGrid GridWireWord

def groupSize (n z q : ℕ) := tally n (fun i=>decide (i%z=q))
def totalQ (x : List Bool) (q : ℕ) := offset (fun p=>quota x p q) (groups x)
abbrev badRow (x : List Bool) (p : ℕ) :=
  0<tally (groups x) (fun q=>decide (CoverFields.sizeOf x p q<quota x p q))
def valid (x : List Bool) :=
  decide (tally (groups x) (fun p=>decide (badRow x p))=0) &&
  decide (tally (groups x) (fun q=> !(decide (totalQ x q=groupSize (elts x) (groups x) q)))=0)

variable {b : ℕ} {a : Store b→List Bool} {n z p q : Store b→ℕ}

noncomputable def groupSizeCode (N : Number n) (Z : Number z) (Q : Number q) :
    Number (fun s=>groupSize (n s) (z s) (q s)) := by
  apply (number (eqTest (remainder (headIndex b) (lift Z)) (lift Q)) N).convert
  intro s; simp only [groupSize,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def quotaSum (A : Routine a) (Q : Number q) : Number (fun s=>totalQ (a s) (q s)) :=
  sumCode (f:=fun s p=>quota (a s) p (q s)) (groupCode A) (quotaCode (lift A) (headIndex b) (lift Q))

noncomputable def reject (A : Routine a) (P : Number p) : Truth (fun s=>decide (badRow (a s) (p s))) := by
  let j := headIndex b
  let bad := CoverTests.strict (sizeCode (lift A) (lift P) j) (quotaCode (lift A) (lift P) j)
  apply (any bad (groupCode A)).convert
  intro s; simp only [badRow,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def checker (A : Routine a) : Truth (fun s=>valid (a s)) := by
  let j := headIndex b
  let z := groupCode A
  let mismatch := neg (eqTest (quotaSum (lift A) j) (groupSizeCode (lift (eltCode A)) (lift z) j))
  apply (conj (none (reject (lift A) j) z) (none mismatch z)).convert
  intro s; simp only [valid,Fin.tail_cons,Fin.cons_zero,lengthNat]

theorem criteria (x : List Bool) : valid x=true ↔
    (∀p q : Fin (groups x),quota x p.val q.val≤CoverFields.sizeOf x p.val q.val) ∧
    ∀q : Fin (groups x),totalQ x q.val=groupSize (elts x) (groups x) q.val := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,tallyZero]
  constructor
  · rintro ⟨a,b⟩; constructor
    · intro p q
      have clean : ¬badRow x p.val := of_decide_eq_false (a p)
      have none_ : tally (groups x) (fun j=>decide (CoverFields.sizeOf x p.val j<quota x p.val j))=0 :=
        Nat.eq_zero_of_not_pos clean
      exact Nat.le_of_not_gt (of_decide_eq_false ((tallyZero _).1 none_ q))
    · intro q
      by_contra no
      have c := b q
      rw [decide_eq_false no] at c
      contradiction
  · rintro ⟨a,b⟩; constructor
    · intro p; apply decide_eq_false
      unfold badRow
      rw [(tallyZero _).2 (fun q=>decide_eq_false (Nat.not_lt_of_le (a p q)))]
      omega
    · intro q; rw [b q];simp

theorem naturalCriteria (x : List Bool) : valid x=true ↔
    (∀p<groups x,∀q<groups x,quota x p q≤CoverFields.sizeOf x p q) ∧
    ∀q<groups x,totalQ x q=groupSize (elts x) (groups x) q := by
  rw [criteria]
  exact ⟨fun ⟨a,b⟩=>⟨fun p hp q hq=>a ⟨p,hp⟩ ⟨q,hq⟩,fun q hq=>b ⟨q,hq⟩⟩,
    fun ⟨a,b⟩=>⟨fun p q=>a p.val p.isLt q.val q.isLt,fun q=>b q.val q.isLt⟩⟩

theorem groupCount {n z : ℕ} (hz : 0<z) (q : Fin z) : groupSize n z q.val=(CoverCapacity.fiber (CoverPool.group (a:=n) hz) q).card := by
  apply tallyCard
  intro i
  simp [CoverCapacity.fiber,CoverPool.group,Fin.ext_iff]

theorem validKey {n m z : ℕ} (sets : Fin m→Finset (Fin n)) (hz : 0<z) (g : List Bool) :
    let key := CoverBuild.key sets z g
    let D := CoverBuild.data sets hz g
    valid key=true ↔ (∀p q : Fin z,D.quota p.val q.val≤D.sizes p.val q.val) ∧
      ∀q : Fin z,Finset.univ.sum (fun p : Fin z=>D.quota p.val q.val)=(CoverCapacity.fiber D.col q).card := by
  intro key D
  have zEq : groups key=z := CoverBuild.zkey sets g
  have nEq : elts key=n := CoverBuild.nkey sets g
  rw [naturalCriteria,zEq,nEq]
  have sums (q : Fin z) : totalQ key q.val=Finset.univ.sum (fun p : Fin z=>D.quota p.val q.val) := by
    rw [totalQ,zEq]; exact (Fin.sum_univ_eq_sum_range _ _).symm
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun p q=>(a p.val p.isLt q.val q.isLt).trans_eq (CoverBuild.sizeKey sets g p.val q.val),fun q=>?_⟩
    exact (sums q).symm.trans ((b q.val q.isLt).trans (groupCount hz q))
  · rintro ⟨a,b⟩
    refine ⟨fun p hp q hq=>(a ⟨p,hp⟩ ⟨q,hq⟩).trans_eq (CoverBuild.sizeKey sets g p q).symm,fun q hq=>?_⟩
    exact (sums ⟨q,hq⟩).trans ((b ⟨q,hq⟩).trans (groupCount hz ⟨q,hq⟩).symm)

def networkScale (x : List Bool) := GridScale.scale (elts x) (groups x) (CoverFields.width x)

noncomputable def scaleCode (alu : BinaryMagnitude.Sound) (A : Routine a) : Number (fun s=>networkScale (a s)) :=
  GridScale.code (@CoverFields.widthCode alu) A (eltCode A) (groupCode A)

end Ssc.CoverValidity


