-- Prove2me | Definitions.hex_fa.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DerivationCoordinateChange
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_DerivationCoordinateChange
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T08:21:42.738977+00:00
-- url     : https://prove2.me/theorems/fa9dd092-0211-476a-a928-5ce233d94696
-- title:
--   Derivation Coordinate Change
-- statement:
--   Definitions and structural lemmas for Derivation Coordinate Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DerivationCoordinateChange.lean

import Mathlib
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PolynomialIntegralityJets
import Definitions.hex_8a.hex_67.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTieAlg
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPowerSeries
noncomputable section
namespace GlobalTheory.Proof.DirectionalDerivative
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.IndefiniteRowSideFullHecke.PolynomialIntegralityJets
section Formal
variable {p : ℕ} [Fact p.Prime] {σ κ : Type}
def dirDer [Fintype σ] (v : σ → ℂ_[p]) : MvPowerSeries σ ℂ_[p] →ₗ[ℂ_[p]] MvPowerSeries σ ℂ_[p] :=
  ∑ k, v k • (pderiv ℂ_[p] k).toLinearMap
end Formal
section Lattice
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {N N' : ℕ}
def vecY (y : Matrix (Fin N') (Fin N) D.host.E) : D.what₂.Tau × Fin N' × Fin N → ℂ_[p] :=
  fun k => tauEmb D lam k.1 (y k.2.1 k.2.2)
def derList (l : List (Matrix (Fin N') (Fin N) D.host.E)) :
    Module.End ℂ_[p] (MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) :=
  (l.map fun y => (dirDer (vecY D lam y) : Module.End ℂ_[p] _)).prod
variable (Y : Submodule (𝓞 D.host.E) (Matrix (Fin N') (Fin N) D.host.E))
def Keeps (v : D.what₂.Tau × Fin N' × Fin N → ℂ_[p]) : Prop :=
  ∀ G, JetsInt D lam Y G → JetsInt D lam Y (dirDer v G)
end Lattice
section Eigen
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {N N' : ℕ}
  {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
end Eigen
end GlobalTheory.Proof.DirectionalDerivative


