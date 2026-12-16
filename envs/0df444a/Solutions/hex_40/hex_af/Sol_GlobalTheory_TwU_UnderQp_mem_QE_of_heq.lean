-- Prove2me | solution 1 for GlobalTheory.TwU.UnderQp.mem_QE_of_heq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:53:07.680563+00:00
-- url     : https://prove2.me/submissions/85cbf68c-0694-419e-a951-66d3bccd1060

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_7f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceUnderTwistPrimeOverTupleRamifiedPrime
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix GlobalTheory.TwU GlobalTheory.TwU.AtTrue
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.UnderQp
namespace GlobalTheory.TwU.UnderQp
theorem _root_.solution {B : Base} {X : PreX B.toPre} (I : TC B X) {Xf : Fields} (hX : Xf = B.fields) {S : Set ℕ} (hS : S = I.S)
    {sel : HeightOneSpectrum (𝓞 Xf.F) → HeightOneSpectrum (𝓞 Xf.E)} (hsel : HEq sel I.sel)
    {tup : I.ι → Tup Xf.F Xf.E Xf.K S} (htup : HEq tup I.tup) (a : I.ι) (P : HeightOneSpectrum (𝓞 B.fields.E))
    (hP : P ∈ I.Q a) (q : ℕ) (hq : (q : 𝓞 B.fields.E) ∈ P.asIdeal) :
    ∃ P' ∈ QE sel (tup a : Chr Xf.F Xf.E Xf.K), (q : 𝓞 Xf.E) ∈ P'.asIdeal := by
  subst hX
  subst hS
  cases hsel
  cases htup
  exact ⟨P, hP, hq⟩
end GlobalTheory.TwU.UnderQp
