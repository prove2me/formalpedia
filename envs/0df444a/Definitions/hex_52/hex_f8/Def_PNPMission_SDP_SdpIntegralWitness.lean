-- Prove2me | Definitions.hex_52.hex_f8.Def_PNPMission_SDP_SdpIntegralWitness
-- name    : PNPMission_SDP_SdpIntegralWitness
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:19:08.257782+00:00
-- url     : https://prove2.me/theorems/52f8ea1d-5d82-551f-a246-6307de58965b
-- title:
--   SDP solver work: Sdp Integral Witness
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/SdpIntegralWitness.lean`).
--
--   Constructive rank-one witnesses embed every Boolean assignment into the
--   actual canonical-variable relaxation. This is not an optimization algorithm.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/SdpIntegralWitness.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/- Constructive rank-one witnesses embed every Boolean assignment into the
actual canonical-variable relaxation. This is not an optimization algorithm. -/
import Definitions.hex_06.hex_b2.Def_PNPMission_SDP_SdpOracleIntegration

open PNP.Gadget PNP.Semantics
namespace PNPMission.BHPZLink.SdpRepair

def booleanSign (b : Bool) : ℚ := if b then -1 else 1

theorem canonicalIndex_name {m : ℕ} (Ψ : Fin m → Clause ℕ) (p : Fin (3*m)) :
    (occVars Ψ).getD (canonicalIndex Ψ p).val 0=(occVars Ψ).getD p.val 0 := by
  change (occVars Ψ).getD ((occVars Ψ).idxOf ((occVars Ψ).getD p.val 0)) 0 = _
  rw [List.getD_eq_getElem?_getD,List.getElem?_idxOf (occName_mem Ψ p)]
  rfl

def assignmentGram {m : ℕ} (Ψ : Fin m → Clause ℕ) (σ : ℕ → Bool) :
    Matrix (Fin (3*m)) (Fin (3*m)) ℚ := fun p q =>
  booleanSign (σ ((occVars Ψ).getD p.val 0))*booleanSign (σ ((occVars Ψ).getD q.val 0))

theorem assignmentGram_symmetric {m : ℕ} (Ψ : Fin m → Clause ℕ) (σ : ℕ → Bool) :
    ∀ p q, assignmentGram Ψ σ p q=assignmentGram Ψ σ q p := by
  intro p q
  unfold assignmentGram
  ring

theorem assignmentGram_diagonal {m : ℕ} (Ψ : Fin m → Clause ℕ) (σ : ℕ → Bool) :
    ∀ p, assignmentGram Ψ σ p p=1 := by
  intro p
  unfold assignmentGram
  generalize σ ((occVars Ψ).getD p.val 0)=b
  cases b <;> norm_num [booleanSign]

theorem assignmentGram_psd {m : ℕ} (Ψ : Fin m → Clause ℕ) (σ : ℕ → Bool) :
    ((assignmentGram Ψ σ).map (fun q : ℚ => (q : ℝ))).PosSemidef := by
  let r : Fin (3*m) → ℝ := fun p => (booleanSign (σ ((occVars Ψ).getD p.val 0)) : ℚ)
  have he : (assignmentGram Ψ σ).map (fun q : ℚ => (q : ℝ)) =
      Matrix.vecMulVec r (star r) := by
    ext p q
    simp [assignmentGram,r,Matrix.vecMulVec]
  rw [he]
  exact Matrix.posSemidef_vecMulVec_self_star r

theorem assignmentGram_lift {m : ℕ} (Ψ : Fin m → Clause ℕ) (σ : ℕ → Bool) :
    (assignmentGram Ψ σ).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)=assignmentGram Ψ σ := by
  ext p q
  change booleanSign (σ ((occVars Ψ).getD (canonicalIndex Ψ p).val 0))*
    booleanSign (σ ((occVars Ψ).getD (canonicalIndex Ψ q).val 0)) = _
  rw [canonicalIndex_name,canonicalIndex_name]
  rfl

theorem assignmentGram_ext {m : ℕ} (Ψ : Fin m → Clause ℕ) (σ : ℕ → Bool)
    (p q : ℕ) (hp : p<3*m) (hq : q<3*m) :
    PNPMission.BHPZLink.ext (assignmentGram Ψ σ) p q =
      booleanSign (σ ((occVars Ψ).getD p 0))*booleanSign (σ ((occVars Ψ).getD q 0)) := by
  simp [PNPMission.BHPZLink.ext,hp,hq,assignmentGram]

theorem assignmentGram_clause {m : ℕ} (Ψ : Fin m → Clause ℕ) (σ : ℕ → Bool) (i : Fin m) :
    ClauseLocal ((assignmentGram Ψ σ).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) i.val (Ψ i) ∧
    clauseSdp ((assignmentGram Ψ σ).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) i.val (Ψ i)=
      (naeClause σ (Ψ i) : ℚ) := by
  have hi:=i.isLt
  have h0 : 3*i.val<3*m := by omega
  have h1 : 3*i.val+1<3*m := by omega
  have h2 : 3*i.val+2<3*m := by omega
  obtain ⟨n0,n1,n2⟩ := occName Ψ i
  rw [assignmentGram_lift]
  unfold ClauseLocal clauseSdp corrA corrB corrD occCorr
  rw [assignmentGram_ext Ψ σ _ _ h0 h1,assignmentGram_ext Ψ σ _ _ h1 h2,
    assignmentGram_ext Ψ σ _ _ h2 h0,n0,n1,n2]
  cases hx : σ ((Ψ i).1.1) <;> cases hy : σ ((Ψ i).2.1.1) <;> cases hz : σ ((Ψ i).2.2.1) <;>
    cases hs0 : (Ψ i).1.2 <;> cases hs1 : (Ψ i).2.1.2 <;> cases hs2 : (Ψ i).2.2.2 <;>
    norm_num [booleanSign,naeClause,litVal,hx,hy,hz,hs0,hs1,hs2]

theorem assignmentGram_score {m : ℕ} (Ψ : Fin m → Clause ℕ) (σ : ℕ → Bool) :
    sdpVal ((assignmentGram Ψ σ).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ=
      (naeVal Ψ σ : ℚ) := by
  unfold sdpVal naeVal
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  exact (assignmentGram_clause Ψ σ i).2

/-- Every Boolean assignment gives an explicitly constructed accepted weak
matrix with exactly the same objective value. No assignment search is used. -/
theorem assignmentGram_weakCheck {m : ℕ} (Ψ : Fin m → Clause ℕ) (σ : ℕ → Bool) :
    weakCheck Ψ (assignmentGram Ψ σ) (assignmentGram_symmetric Ψ σ)=true := by
  apply (weakCheck_iff Ψ _ _).mpr
  refine ⟨assignmentGram_diagonal Ψ σ,?_,?_⟩
  · intro i
    rcases (assignmentGram_clause Ψ σ i).1 with ⟨h0,h1,h2,h3⟩
    unfold SlackLocal
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  · exact (assignmentGram_psd Ψ σ).add ((Matrix.PosSemidef.one :
      (1 : Matrix (Fin (3*m)) (Fin (3*m)) ℝ).PosSemidef).smul (by norm_num : (0:ℝ)≤1/100000))

end PNPMission.BHPZLink.SdpRepair


