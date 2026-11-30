-- Prove2me | Definitions.hex_9a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TotalDegreeLeOfMemFFV
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_TotalDegreeLeOfMemFFV
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T21:43:53.833829+00:00
-- url     : https://prove2.me/theorems/9a41e39b-8149-567c-a1d7-278e382ea38b
-- title:
--   Total Degree Le Of Mem FFV
-- statement:
--   Definitions and structural lemmas for Total Degree Le Of Mem FFV, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TotalDegreeLeOfMemFFV.lean

import Mathlib
import Definitions.hex_38.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ChartValueBoundRamified
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_55.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_HarmSecond
import Definitions.hex_c1.hex_74.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_PlacePartEigenLifts
import Definitions.hex_ab.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicValueCopiesGaugeIndependent
import Definitions.hex_34.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsAreEigenvectors
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RamChartCmp
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory.IndefiniteRowSideFullHecke.PlacePartEigenLifts GlobalTheory.PowGerm GlobalTheory.HarmCopies
open Matrix
section Val
variable (T : CDVR) (e : ℕ)
end Val
section Values
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
variable {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io}
def colVal (C : IntegralChartA3 Xo c T io y) (k : ℕ) {n : ℕ} (f : Fin n → Germ.PS T.Fr 1 (chD C.ch))
    (P : MvPolynomial (LtN Dw n) T.Fr) : T.Fr :=
  letI := io.toAlgebra
  ∑ mo ∈ P.support, P.coeff mo *
    ∏ b, C.ch.B.nabVal T.Fr C.ch.h H.w0 k (f b) C.ch.uvec (MvPolynomial.monomial (colOf mo b) 1)
end Values
section Lifts
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
variable {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io}
def actM (C : IntegralChartA3 Xo c T io y) (a : 𝓞 E) : Matrix (Fin (chD C.ch)) (Fin (chD C.ch)) T.Fr :=
  letI := io.toAlgebra
  dAct T.Fr C.ch.B a
def intLift (C : IntegralChartA3 Xo c T io y) (φ : Lt1 Dw → Fin (chD C.ch) → T.V) (ℓ : Lt1 Dw) : HK C :=
  letI := io.toAlgebra
  (C.ch.uvec ℓ, fun i => algebraMap T.V T.Fr (φ ℓ i) - (sg1 T.Fr C.ch.h).mulVec (C.ch.uvec ℓ) i)
def PairingLifts {π : Type} (e : ℕ) (β : ℝ) (pr : (E →+* ℂ) → π) (s : (E →+* ℂ) → Bool)
    (C : IntegralChartA3 Xo c T io y) (φ : Lt1 Dw → Fin (chD C.ch) → T.V) (ψ : Lt1 Dw → Fin (chD C.ch) → T.Fr) : Prop :=
  letI := io.toAlgebra
  (∀ ℓ i, (((-β : ℝ)) : EReal) ≤ nval T.V e (ψ ℓ i)) ∧
  (∀ ℓ ℓ' : Lt1 Dw, ℓ'.1 ≠ ComplexEmbedding.conjugate ℓ.1 →
    ∑ i, (algebraMap T.V T.Fr (φ ℓ' i) + ψ ℓ' i - (sg1 T.Fr C.ch.h).mulVec (C.ch.uvec ℓ') i) * C.ch.uvec ℓ i = 0) ∧
  OppositePairVanishing T.Fr (fun ℓ : Lt1 Dw => pr ℓ.1) (fun ℓ => s ℓ.1) (intLift C φ) (intLift C φ) ∧
  OppositePairVanishing T.Fr (fun ℓ : Lt1 Dw => pr ℓ.1) (fun ℓ => s ℓ.1) (fun ℓ => (0, ψ ℓ)) (intLift C φ) ∧
  OppositePairVanishing T.Fr (fun ℓ : Lt1 Dw => pr ℓ.1) (fun ℓ => s ℓ.1) (intLift C φ) (fun ℓ => (0, ψ ℓ))
def NoOwnType (C : IntegralChartA3 Xo c T io y) (ψ : Lt1 Dw → Fin (chD C.ch) → T.Fr) : Prop :=
  ∀ ℓ ℓ' : Lt1 Dw, ℓ.1 = ComplexEmbedding.conjugate ℓ'.1 → ψ ℓ ⬝ᵥ dir C ℓ' = 0
end Lifts
end GlobalTheory.RamChartCmp


