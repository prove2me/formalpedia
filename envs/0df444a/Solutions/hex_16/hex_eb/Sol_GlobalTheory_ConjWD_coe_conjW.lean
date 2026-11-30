-- Prove2me | solution 1 for GlobalTheory.ConjWD.coe_conjW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:18:18.765216+00:00
-- url     : https://prove2.me/submissions/b388bcea-35e9-478d-9fbe-bdd93386e9bc

import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_89.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAevalEqSmulOnEigenspace
import Definitions.hex_16.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecompositionElementFrobeniusPowerStatement
import Definitions.hex_c4.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaLiftOfResidualTrivialStatement
import Definitions.hex_d3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneRelUnique
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix MeasureTheory TensorProduct Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.ConjWD
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace GlobalTheory.ConjWD
theorem _root_.solution (g : G E Ω) (hg : g ∈ Dec (F := E) A) (σ : Weil h) :
    (conjW g hg σ : G E Ω) = g * σ * g⁻¹ := rfl
end GlobalTheory.ConjWD
