-- Prove2me | solution 1 for GlobalTheory.ShapeNeg.Shape.card_ker_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:48:43.603998+00:00
-- url     : https://prove2.me/submissions/51202315-ac8f-4ea0-90fb-f59fa9da31f4

import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_03.hex_df.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_Statement
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_a5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCardTorsionLevelFractionRingQuot
import Definitions.hex_35.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionShapeOfTorsionCounts
import Theorems.hex_9c.hex_01.Thm_GlobalTheory_ShapeNeg_levKO_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
noncomputable section
open GlobalTheory GlobalTheory.ShapeNeg GlobalTheory.ShapeNeg.Shape
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.ShapeNeg.Shape
theorem _root_.solution [Finite (IsLocalRing.ResidueField O)] {ϖ : O} (hϖ : Irreducible ϖ)
    {H : Type} [AddCommGroup H] [Module O H] {a : ℕ} {F : Type} [AddCommGroup F] [Module O F]
    (φ : H ≃ₗ[O] (Fin a → Formalism.NG.KO O) × F) (n : ℕ) :
    Nat.card (LinearMap.ker (ϖ ^ n • LinearMap.id : H →ₗ[O] H)) =
      (Nat.card (IsLocalRing.ResidueField O) ^ n) ^ a *
        Nat.card (LinearMap.ker (ϖ ^ n • LinearMap.id : F →ₗ[O] F)) := by
  have hK : Nat.card (LinearMap.ker (ϖ ^ n • LinearMap.id : Formalism.NG.KO O →ₗ[O] Formalism.NG.KO O)) =
      Nat.card (IsLocalRing.ResidueField O) ^ n :=
    (levKO_card hϖ (LinearEquiv.refl O (Formalism.NG.KO O)) n).2
  have h1 : Nat.card (LinearMap.ker (ϖ ^ n • LinearMap.id : H →ₗ[O] H)) =
      Nat.card (LinearMap.ker (ϖ ^ n • LinearMap.id :
        (Fin a → Formalism.NG.KO O) × F →ₗ[O] (Fin a → Formalism.NG.KO O) × F)) :=
    Nat.card_congr (levCongr φ (ϖ ^ n))
  rw [h1, Nat.card_congr (kerProd (ϖ ^ n)), Nat.card_prod, Nat.card_fun, hK, Nat.card_eq_fintype_card (α := Fin a), Fintype.card_fin]
end GlobalTheory.ShapeNeg.Shape
