-- Prove2me | Definitions.hex_e9.hex_e6.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocMeas
-- name    : Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocMeas
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T20:12:45.126921+00:00
-- url     : https://prove2.me/theorems/e9e639bf-1c58-59af-996d-3e7828508856
-- title:
--   Loc Meas
-- statement:
--   Definitions and structural lemmas for Loc Meas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/LocMeas.lean

import Definitions.hex_14.hex_8c.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_ExtendedCharacterCongrOfTame
import Mathlib
import Definitions.hex_60.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsNrm
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_07.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalFieldTopologyNormBallsStatement
import Definitions.hex_60.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MatrixHaarRightTranslateStatement
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val MeasureTheory
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl instMeasMat)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
def dM [MeasurableSpace (Cv v)] (μ : Measure (Cv v)) (n m : ℕ) :
    Measure (Matrix (Fin n) (Fin m) (Cv v)) :=
  (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin m => μ : Measure (Fin n → Fin m → Cv v))
structure Pack [MeasurableSpace (Cv v)] (μ : Measure (Cv v)) : Prop where
  sf : SigmaFinite μ
  sc : SecondCountableTopology (Cv v)
  pos : ∀ n m, (dM μ n m).IsOpenPosMeasure
  one : μ {x | Valued.v x ≤ 1} = 1
  scale : ∀ c : Cv v, c ≠ 0 → ∀ S, MeasurableSet S →
    μ ((· * c) ⁻¹' S) = ENNReal.ofReal (absV v c)⁻¹ * μ S
  left : ∀ n m, ∀ k ∈ KGL v n, Measure.map (fun x => k.1 * x) (dM μ n m) = dM μ n m
  right : ∀ n m, ∀ k ∈ KGL v m, Measure.map (fun x => x * k.1) (dM μ n m) = dM μ n m
  prod : ∀ r d c, MeasurePreserving
    (fun x : Matrix (Fin (r + d)) (Fin (r + c)) (Cv v) => ((bAA x, bDA x), (bAD x, bDD x)))
    (dM μ (r + d) (r + c)) (((dM μ r r).prod (dM μ d r)).prod ((dM μ r c).prod (dM μ d c)))
end CompanionTheory.D.Upq.DoubleCosetLemmas


