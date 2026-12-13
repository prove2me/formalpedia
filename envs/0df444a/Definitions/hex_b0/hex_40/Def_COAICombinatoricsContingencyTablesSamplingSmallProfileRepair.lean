-- Prove2me | Definitions.hex_b0.hex_40.Def_COAICombinatoricsContingencyTablesSamplingSmallProfileRepair
-- name    : COAICombinatoricsContingencyTablesSamplingSmallProfileRepair
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T04:37:08.195532+00:00
-- url     : https://prove2.me/theorems/b040af60-62b3-5664-82af-21a7ecea3276
-- title:
--   Contingency COAICombinatoricsContingencyTablesSamplingSmallProfileRepair
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_71.hex_a7.Def_COAICombinatoricsContingencyTablesSamplingPhysicalGraphVertices
import Definitions.hex_7d.hex_07.Def_COAICombinatoricsContingencyTablesSamplingRepairResiduals

namespace OAI

/-! # Literal small-profile repair and its typewise inverse -/

namespace ContingencyTables.SmallGraphProfiles

open scoped Classical
open SmallContextCoordinates SmallContextFibres PhysicalCompletionFibres FirstPaperProfiles

universe u

variable {I J : Type u} [LinearOrder I] [LinearOrder J]

noncomputable def repairedProfile (small : I → J → Bool) (B : I → J → ℕ)
    (z : SmallProfile small) (s t : I×J) : SmallProfile small := fun a =>
  if a.2 then B a.1.val.1 a.1.val.2-repairMatrix (smallView small z false) s t a.1.val.1 a.1.val.2
  else repairMatrix (smallView small z false) s t a.1.val.1 a.1.val.2

lemma repairMatrix_pointwise (x y : I → J → ℕ) (s t : I×J) (i : I) (j : J)
    (h : x i j=y i j) : repairMatrix x s t i j=repairMatrix y s t i j := by
  simp only [repairMatrix,transferInt,h]

lemma repairedProfile_bounded (small : I → J → Bool) (B : I → J → ℕ)
    (z : SmallProfile small) (s t : I×J)
    (hcap : ∀ a : Cells small,repairMatrix (smallView small z false) s t a.val.1 a.val.2 ≤ B a.val.1 a.val.2) :
    ∀ a,repairedProfile small B z s t a ≤ B a.1.val.1 a.1.val.2 := by
  rintro ⟨a,b⟩
  cases b
  · exact hcap a
  · exact Nat.sub_le _ _

lemma repairedProfile_balanced (small : I → J → Bool) (B : I → J → ℕ)
    (z : SmallProfile small) (s t : I×J)
    (hcap : ∀ a : Cells small,repairMatrix (smallView small z false) s t a.val.1 a.val.2 ≤ B a.val.1 a.val.2) :
    Balanced small B (repairedProfile small B z s t) := by
  intro i j
  cases hij : small i j
  · simp only [smallView,smallQ,hij,Bool.false_eq_true,↓reduceDIte]
  · simp only [smallView,smallQ,hij,dif_pos,repairedProfile,Bool.false_eq_true,↓reduceIte]
    exact (Nat.sub_sub_self (hcap ⟨(i,j),hij⟩)).symm

/-- Fixed ordered defect labels recover both old views from the literal
repaired profile; this does not forget the column-view complement. -/
theorem repairedProfile_injective (small : I → J → Bool) (B : I → J → ℕ)
    (s t : I×J) (z w : SmallProfile small)
    (hz : ∀ a,z a ≤ B a.1.val.1 a.1.val.2) (hw : ∀ a,w a ≤ B a.1.val.1 a.1.val.2)
    (hdz : IsDefect (smallView small z false) (smallQ small B z) s t)
    (hdw : IsDefect (smallView small w false) (smallQ small B w) s t)
    (he : repairedProfile small B z s t=repairedProfile small B w s t) : z=w := by
  have hx (a : Cells small) : z (a,false)=w (a,false) := by
    have heta : (⟨(a.val.1,a.val.2),a.property⟩ : Cells small)=a := Subtype.ext (Prod.eta a.val)
    have hh := congrArg (fun p : SmallProfile small => (p (a,false):ℤ)) he
    change (repairMatrix (smallView small z false) s t a.val.1 a.val.2:ℤ)=
      (repairMatrix (smallView small w false) s t a.val.1 a.val.2:ℤ) at hh
    rw [repairMatrix_cast hdz,repairMatrix_cast hdw] at hh
    simp only [transferInt,smallView,a.property,dif_pos] at hh
    simp only [heta] at hh
    omega
  funext a
  rcases a with ⟨a,b⟩
  cases b
  · exact hx a
  · have hdz' := hdz.2 a.val.1 a.val.2
    have hdw' := hdw.2 a.val.1 a.val.2
    have heta : (⟨(a.val.1,a.val.2),a.property⟩ : Cells small)=a := Subtype.ext (Prod.eta a.val)
    simp only [smallQ,smallView,a.property,dif_pos,transferInt] at hdz' hdw'
    simp only [heta,hx a] at hdz' hdw'
    have hzb := hz (a,true)
    have hwb := hw (a,true)
    dsimp only at hzb hwb
    omega

end ContingencyTables.SmallGraphProfiles

end OAI


