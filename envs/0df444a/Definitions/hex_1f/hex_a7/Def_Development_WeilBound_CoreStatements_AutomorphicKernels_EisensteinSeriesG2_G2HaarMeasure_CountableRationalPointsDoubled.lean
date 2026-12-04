-- Prove2me | Definitions.hex_1f.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_CountableRationalPointsDoubled
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_CountableRationalPointsDoubled
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T02:27:11.319482+00:00
-- url     : https://prove2.me/theorems/1fa77bd4-6f96-5263-abc7-2d80d8d6ef98
-- title:
--   Countable Rational Points Doubled
-- statement:
--   Definitions and structural lemmas for Countable Rational Points Doubled, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/EisensteinSeriesG2/G2HaarMeasure/CountableRationalPointsDoubled.lean

import Definitions.hex_2a.hex_4b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_AdelicHomeomorphisms_IsTopologicalGroupG2
import Definitions.hex_9c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryCountableDiscrete
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
namespace GlobalTheory.EisBL.DoubledGroupTopology
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem isClosed_UG {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [TopologicalSpace B] [IsTopologicalRing B]
    [T2Space B] (c : B →ₐ[A] B) (hc : Continuous c) {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι B) :
    IsClosed (UG c J : Set (GL ι B)) := by
  have hf : Continuous fun g : GL ι B => (g : Matrix ι ι B)ᵀ * J * (g : Matrix ι ι B).map c :=
    ((Units.continuous_val.matrix_transpose).matrix_mul continuous_const).matrix_mul
      (Units.continuous_val.matrix_map hc)
  exact isClosed_singleton.preimage hf
theorem continuous_cA (σ : E →ₐ[F] E) : Continuous (cA (F := F) (E := E) σ) :=
  IsModuleTopology.continuous_of_linearMap (cA σ).toLinearMap
theorem isClosed_doubled_group (σ : E →ₐ[F] E) {n : ℕ} (Y : Spc F E n) :
    IsClosed (UG (cA σ) (dbl (incM F Y.J)) : Set (GL (Fin n ⊕ Fin n) (AE F E))) :=
  isClosed_UG (cA σ) (continuous_cA σ) _
instance t2GL {ι : Type} [Fintype ι] [DecidableEq ι] : T2Space (GL ι (AE F E)) :=
  Units.isEmbedding_embedProduct.t2Space
instance secondCountableGL {ι : Type} [Fintype ι] [DecidableEq ι] : SecondCountableTopology (GL ι (AE F E)) := by
  have : SecondCountableTopology (Matrix ι ι (AE F E)) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → AE F E))
  have : SecondCountableTopology (Matrix ι ι (AE F E))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology
instance locCompactGL {ι : Type} [Fintype ι] [DecidableEq ι] : LocallyCompactSpace (GL ι (AE F E)) := by
  have : LocallyCompactSpace (Matrix ι ι (AE F E)) := inferInstanceAs (LocallyCompactSpace (ι → ι → AE F E))
  have : LocallyCompactSpace (Matrix ι ι (AE F E))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  exact Units.isClosedEmbedding_embedProduct.locallyCompactSpace
variable {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
instance t2G2 : T2Space (G2 σ Y) := inferInstance
instance secondCountable_adelic_GL2 : SecondCountableTopology (G2 σ Y) :=
  (isClosed_doubled_group σ Y).isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
instance locallyCompactDoubledGroup : LocallyCompactSpace (G2 σ Y) :=
  (isClosed_doubled_group σ Y).isClosedEmbedding_subtypeVal.locallyCompactSpace
end GlobalTheory.EisBL.DoubledGroupTopology


