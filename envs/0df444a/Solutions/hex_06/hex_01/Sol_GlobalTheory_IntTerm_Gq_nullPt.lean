-- Prove2me | solution 1 for GlobalTheory.IntTerm.Gq_nullPt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:19:52.286637+00:00
-- url     : https://prove2.me/submissions/d57f6c8f-a027-4aca-ae4a-fbc61b9b24a1

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_c8.hex_66.Thm_GlobalTheory_IntTerm_ptEntry_replicate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E] [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {T T' : E} {P A B : Matrix (Fin n) (Fin (r + 1)) E} {Λ : Submodule (𝓞 E) (Fin n → E)}
omit [NumberField E]
theorem solution {ζ : E} (hζ : ζ ≠ 0) (h : ζ * σ ζ = T * T') :
    Gq σ T T' (Formalism.MainNotions.S.ptMat (nullPt σ T T' r)) = 0 := by
  have k : ∃ w : Formalism.MainNotions.S.Point E (r + 1), Gq σ T T' (Formalism.MainNotions.S.ptMat w) = 0 := by
    let w : Formalism.MainNotions.S.Point E (r + 1) := ⟨List.replicate r ((1 : E), 1) ++ [(ζ, 1)], fun b hb => by
      rcases List.mem_append.1 hb with hb | hb
      · rw [List.eq_of_mem_replicate hb]; simp
      · rw [List.mem_singleton.1 hb]; simpa using hζ, by simp⟩
    have e : Formalism.MainNotions.S.ptMat w = Matrix.diagonal fun a => if a = Fin.last r then ζ else 1 := by
      ext a b
      have := a.2
      rw [Formalism.MainNotions.S.ptMat, ptEntry_replicate, Matrix.diagonal_apply]
      simp only [Fin.ext_iff, Fin.val_last]
      split_ifs <;> first | rfl | omega
    have h1 : (Formalism.MainNotions.S.ptMat w).det = ζ := by
      simp [e, Fin.prod_univ_castSucc, (Fin.castSucc_lt_last _).ne]
    have h2 : SgAlg.lead (Formalism.MainNotions.S.ptMat w) r (Nat.le_succ r) = 1 := by
      rw [SgAlg.lead, e, Matrix.submatrix_diagonal _ _ (Fin.castLE_injective _), Matrix.det_diagonal]
      exact Finset.prod_eq_one fun i _ => if_neg (Fin.castSucc_lt_last i).ne
    exact ⟨w, by rw [Gq, h1, h2, h, map_one]; ring⟩
  rw [nullPt, dif_pos k]; exact k.choose_spec
