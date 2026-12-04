-- Prove2me | solution 1 for GlobalTheory.Mem.LevZero.not_both_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:20:34.258343+00:00
-- url     : https://prove2.me/submissions/cfc9a288-132c-4347-b0d4-5fc9bcfd4636

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2d.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitIntPI
import Definitions.hex_f0.hex_50.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SelfDualPI
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_1d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnLevelOfStepZeroFormsLevelTrueColumns

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevZero
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.LevZero
theorem _root_.solution {p q : ℕ} (h : Nat.Coprime p q) (v : HeightOneSpectrum (𝓞 F)) (hp : (p : 𝓞 F) ∈ v.asIdeal)
    (hq : (q : 𝓞 F) ∈ v.asIdeal) : False := by
  obtain ⟨a, b, hab⟩ : IsCoprime (p : 𝓞 F) (q : 𝓞 F) := Nat.Coprime.cast h
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (hab ▸ v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hp) (v.asIdeal.mul_mem_left _ hq)))
end GlobalTheory.Mem.LevZero
