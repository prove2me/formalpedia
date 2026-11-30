-- Prove2me | Definitions.hex_38.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAbelianizedGaloisHomOfClosureIso
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAbelianizedGaloisHomOfClosureIso
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T01:10:44.338695+00:00
-- url     : https://prove2.me/theorems/38fd96b0-3e61-5018-a29c-3e4d69caa2ee
-- title:
--   Exists Abelianized Galois Hom Of Closure Iso
-- statement:
--   Definitions and structural lemmas for Exists Abelianized Galois Hom Of Closure Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAbelianizedGaloisHomOfClosureIso.lean

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_42.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocUnitApply
import Definitions.hex_d0.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousBijectiveAbelianizationOfAlgEqui
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
namespace GlobalTheory.HeckeGal
def conjGal {E Ω E' Ω' : Type} [Field E] [Field Ω] [Algebra E Ω] [Field E'] [Field Ω'] [Algebra E' Ω']
    (φ : Ω ≃+* Ω') (j : E →+* E') (hφ : ∀ x, φ (algebraMap E Ω x) = algebraMap E' Ω' (j x)) :
    (Ω' ≃ₐ[E'] Ω') →* (Ω ≃ₐ[E] Ω) where
  toFun τ :=
    { toRingEquiv := (φ.trans τ.toRingEquiv).trans φ.symm
      commutes' := fun x => by
        show φ.symm (τ (φ (algebraMap E Ω x))) = algebraMap E Ω x
        rw [hφ, AlgEquiv.commutes, ← hφ, RingEquiv.symm_apply_apply] }
  map_one' := by
    ext z
    show φ.symm (φ z) = z
    exact φ.symm_apply_apply z
  map_mul' τ τ' := by
    ext z
    show φ.symm ((τ * τ') (φ z)) = φ.symm (τ (φ (φ.symm (τ' (φ z)))))
    rw [RingEquiv.apply_symm_apply]
    rfl
end GlobalTheory.HeckeGal


