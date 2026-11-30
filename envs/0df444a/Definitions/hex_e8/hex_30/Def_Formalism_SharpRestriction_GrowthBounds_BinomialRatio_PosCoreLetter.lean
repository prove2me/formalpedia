-- Prove2me | Definitions.hex_e8.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PosCoreLetter
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PosCoreLetter
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:14:07.432334+00:00
-- url     : https://prove2.me/theorems/e830f66c-ff4c-544a-aa93-f6f878b2abde
-- title:
--   Pos Core Letter
-- statement:
--   Definitions and structural lemmas for Pos Core Letter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PosCoreLetter.lean

import Definitions.hex_ac.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_DualLat
import Definitions.hex_3a.hex_a1.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSidePos
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.L2.G.Model
def SharpFormAt : Prop :=
  ∀ (p n' : ℕ) (W Qq O Kf : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (jO : W →+* O) (w : O),
    HidaSetting p n' W Qq O Kf ι σ jO w →
    ∀ (m d : ℕ) (vec : Bool), 1 ≤ m →
    ∃ B : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf →ₗ[Kf] MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf →ₗ[Kf] Kf,
      (∀ (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (P Q : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf),
        B (rowAct Kf g P) Q = B P (rowAct Kf g.transpose Q)) ∧
      (∀ Q ∈ dualWeyl Kf (m + 1) (m + 1) (nuOf (letterWt m d vec)),
        (∀ P ∈ dualWeyl Kf (m + 1) (m + 1) (nuOf (letterWt m d vec)), B P Q = 0) → Q = 0) ∧
      (∀ Q ∈ dualWeyl Kf (m + 1) (m + 1) (nuOf (letterWt m d vec)),
        (∀ P ∈ nabO O Kf m (nuOf (letterWt m d vec)), B P Q ∈ Set.range (algebraMap O Kf)) →
          Q ∈ nabO O Kf m (nuOf (letterWt m d vec))) ∧
      (∀ Q ∈ nabO O Kf m (nuOf (letterWt m d vec)), ∀ P ∈ nabO O Kf m (nuOf (letterWt m d vec)),
        B P (((p : Kf) ^ (m * Nat.log p d)) • Q) ∈ Set.range (algebraMap O Kf))
end Formalism.MainNotions.ColumnSystems.Pf


