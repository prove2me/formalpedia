-- Prove2me | Definitions.hex_e8.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SettingCharZeroAt
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SettingCharZeroAt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:27:33.50023+00:00
-- url     : https://prove2.me/theorems/e8d6cf58-4c5f-4aa8-9218-7437c8589e91
-- title:
--   Setting Char Zero At
-- statement:
--   Definitions and structural lemmas for Setting Char Zero At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SettingCharZeroAt.lean

import Definitions.hex_e8.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PosCoreLetter
import Definitions.hex_93.hex_a5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_WeylFormNondegenerateGlobal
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.L2.G.Model Formalism.L2.G.Model.TS
def SharpDAt : Prop :=
  ∀ (p : ℕ) (O Kf : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    [IsFractionRing O Kf] [CharZero Kf], p.Prime → ¬ IsUnit ((p : ℕ) : O) →
    ∀ (m d : ℕ) (vec : Bool), 1 ≤ m →
    ∀ Q ∈ Formalism.L2.G.Model.nabO O Kf m (nuOf (letterWt m d vec)), ∀ P ∈ Formalism.L2.G.Model.nabO O Kf m (nuOf (letterWt m d vec)),
      (fockR (hw Kf (le_refl (m + 1)) (nuOf (letterWt m d vec))) (hw Kf (le_refl (m + 1)) (nuOf (letterWt m d vec))))⁻¹ *
        fockR P (((p : Kf) ^ (m * Nat.log p d)) • Q) ∈ Set.range (algebraMap O Kf)
def SettingCharZeroAt : Prop :=
  ∀ (p n' : ℕ) (W Qq O Kf : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (jO : W →+* O) (w : O),
    HidaSetting p n' W Qq O Kf ι σ jO w → CharZero Kf ∧ ¬ IsUnit ((p : ℕ) : O)
end Formalism.MainNotions.ColumnSystems.Pf


