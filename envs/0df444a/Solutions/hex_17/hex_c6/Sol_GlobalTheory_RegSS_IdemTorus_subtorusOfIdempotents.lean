-- Prove2me | solution 1 for GlobalTheory.RegSS.IdemTorus.subtorusOfIdempotents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:10:01.711885+00:00
-- url     : https://prove2.me/submissions/5f2ad011-ae9a-4af1-b5ea-52ce457d602d

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitSubtorusOfIdempotentFamily
import Theorems.hex_6b.hex_7a.Thm_GlobalTheory_RegSS_IdemTorus_idemLin_commute
import Theorems.hex_ee.hex_5a.Thm_GlobalTheory_RegSS_IdemTorus_idemLin_map
import Theorems.hex_46.hex_ac.Thm_GlobalTheory_RegSS_IdemTorus_adj_idemLin
import Theorems.hex_0d.hex_50.Thm_GlobalTheory_RegSS_IdemTorus_idemLin_swap
import Theorems.hex_fc.hex_ad.Thm_GlobalTheory_RegSS_IdemTorus_idemCoef_swap
import Theorems.hex_af.hex_c1.Thm_GlobalTheory_RegSS_IdemTorus_sigR_idemCoef
import Theorems.hex_fc.hex_25.Thm_GlobalTheory_RegSS_IdemTorus_tmul_right_injective
import Theorems.hex_67.hex_a9.Thm_GlobalTheory_RegSS_IdemTorus_idemFam_facts
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a8.hex_14.Thm_GlobalTheory_RegSS_adj_map
import Theorems.hex_42.hex_0c.Thm_GlobalTheory_RegSS_inclE_conj
import Theorems.hex_0c.hex_6a.Thm_GlobalTheory_RegSS_isUnit_det_map
import Theorems.hex_39.hex_21.Thm_GlobalTheory_RegSS_mem_UJ_iff_mul_adj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.IdemTorus
namespace GlobalTheory.RegSS.IdemTorus
theorem _root_.solution : SubtorusOfIdempotents := by
  intro F E _ _ _ _ n _ _ σ J γ hR hA s ε h
  obtain ⟨hi, ho, had, hγ⟩ := idemFam_facts hR hA h
  have hJ' : ∀ (R : Type) [CommRing R] [Algebra F R], IsUnit (J.map (inclE (F := F) R)).det :=
    fun R _ _ => isUnit_det_map _ hR.nondeg
  have hadR : ∀ (R : Type) [CommRing R] [Algebra F R] (k : Fin s ⊕ Fin s),
      adj (sigR σ R) (J.map (inclE (F := F) R)) (idemFamR σ J ε R k) = idemFamR σ J ε R k.swap := by
    intro R _ _ k
    simp only [idemFamR]
    rw [adj_map (σ : E →+* E) (sigR σ R) (inclE R) (inclE_conj σ R) hR.nondeg, had]
  have hadjHom : ∀ (R : Type) [CommRing R] [Algebra F R] (t : Fin s → Rˣ),
      adj (sigR σ R) (J.map (inclE (F := F) R)) (idemHom hi ho R t) = idemHom hi ho R t⁻¹ := by
    intro R _ _ t
    show adj _ _ (idemLin _ _) = idemLin _ _
    rw [adj_idemLin _ (hJ' R)]
    have e1 : (fun k => adj (sigR σ R) (J.map (inclE (F := F) R)) (idemFamR σ J ε R k)) =
        fun k => idemFamR σ J ε R k.swap := funext (hadR R)
    have e2 : (fun k => sigR σ R (idemCoef R t k)) = idemCoef R t := funext (sigR_idemCoef σ R t)
    rw [e1, e2, idemLin_swap, idemCoef_swap]
  refine ⟨⟨(fun R _ _ => (idemHom hi ho R).toHomUnits), ?_, ?_, ?_⟩, ?_⟩
  · intro R _ _ t
    refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
    · refine (mem_UJ_iff_mul_adj (sigR σ R) (hJ' R) _).2 ?_
      rw [MonoidHom.coe_toHomUnits, hadjHom, ← map_mul, mul_inv_cancel, map_one]
    · refine Subgroup.mem_centralizer_singleton_iff.2 (Units.ext ?_)
      show idemHom hi ho R t * (γ : Matrix n n E).map (inclE (F := F) R) =
        (γ : Matrix n n E).map (inclE (F := F) R) * idemHom hi ho R t
      refine (idemLin_commute _ _ (fun k => ?_) _).eq.symm
      show (γ : Matrix n n E).map (inclE (F := F) R) * (idemFam σ J ε k).map (inclE (F := F) R) =
        (idemFam σ J ε k).map (inclE (F := F) R) * (γ : Matrix n n E).map (inclE (F := F) R)
      rw [← Matrix.map_mul, ← Matrix.map_mul, hγ]
  · intro R _ _ a b hab
    funext i
    apply Units.ext
    have h1 := congrArg (fun g : GL n (E ⊗[F] R) =>
      (g : Matrix n n (E ⊗[F] R)) * idemFamR σ J ε R (.inl i)) hab
    change idemLin _ (idemCoef R a) * _ = idemLin _ (idemCoef R b) * _ at h1
    rw [idemLin_mul_idem (idemFamR_idem hi R) (idemFamR_orth ho R),
      idemLin_mul_idem (idemFamR_idem hi R) (idemFamR_orth ho R)] at h1
    obtain ⟨k, l, hkl⟩ : ∃ k l, ε i k l ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact h.2.1 i (Matrix.ext hc)
    have h2 := congrFun (congrFun h1 k) l
    simp [idemFamR, idemFam, idemCoef, inclE, Algebra.TensorProduct.tmul_mul_tmul] at h2
    exact tmul_right_injective hkl R h2
  · intro R S _ _ _ _ f t
    refine Units.ext ?_
    show idemLin (idemFamR σ J ε S) (idemCoef S _) =
      (idemLin (idemFamR σ J ε R) (idemCoef R t)).map
        (Algebra.TensorProduct.map (AlgHom.id F E) f).toRingHom
    rw [idemLin_map]
    congr 1
    · funext k
      simp only [idemFamR, Matrix.map_map]
      congr 1
      funext x
      simp [inclE]
    · funext k
      cases k <;> simp [idemCoef]
  · intro R _ _ t i
    exact idemLin_mul_idem (idemFamR_idem hi R) (idemFamR_orth ho R) _ (.inl i)
end GlobalTheory.RegSS.IdemTorus
