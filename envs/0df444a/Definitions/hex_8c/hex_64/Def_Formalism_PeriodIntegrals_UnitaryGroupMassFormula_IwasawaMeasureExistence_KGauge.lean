-- Prove2me | Definitions.hex_8c.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_KGauge
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_KGauge
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T18:05:46.509932+00:00
-- url     : https://prove2.me/theorems/8c64645c-8bae-527a-8884-07e41bbd43e0
-- title:
--   KGauge
-- statement:
--   Definitions and structural lemmas for KGauge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/KGauge.lean

import Definitions.hex_e7.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_IwasawaVolumeBoundOf
import Definitions.hex_1a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_EqSmulOfSub
import Mathlib
import Definitions.hex_6a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AlgebraMapIntMemIntAd
import Theorems.hex_28.hex_ab.Thm_Formalism_HermitianLatticeCounting_Final_S7_conjInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.IwaMeasEx.Gauge
open MeasureTheory Topology Filter Set
open scoped ENNReal NNReal Pointwise
open Formalism.MainNotions.S
section Riem
variable {n : ℕ}
abbrev MatR (n : ℕ) : Type := EuclideanSpace ℝ (Fin n × Fin n × Bool)
def realifyM (X : Matrix (Fin n) (Fin n) ℂ) : MatR n :=
  WithLp.toLp 2 (fun p => if p.2.2 then (X p.1 p.2.1).im else (X p.1 p.2.1).re)
def toMat (x : MatR n) : Matrix (Fin n) (Fin n) ℂ := fun i j => ⟨x.ofLp (i, j, false), x.ofLp (i, j, true)⟩
def expU (x : MatR n) : (Matrix (Fin n) (Fin n) ℂ)ˣ := (Matrix.isUnit_exp (toMat x)).unit
variable {ε : Fin n → Bool}
def lieOf (H : Subgroup (Formalism.REAL.UJ ε)) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X | ∀ t : ℝ, ∃ h ∈ H, uMat h = NormedSpace.exp ((t : ℂ) • X)}
def lieSp (H : Subgroup (Formalism.REAL.UJ ε)) : Submodule ℝ (MatR n) :=
  Submodule.span ℝ (realifyM '' lieOf H)
def conjInv (H : Subgroup (Formalism.REAL.UJ ε)) (y : Formalism.REAL.UJ ε) : Subgroup (Formalism.REAL.UJ ε) :=
  H.map (MulAut.conj y⁻¹).toMonoidHom
def expSetY (H : Subgroup (Formalism.REAL.UJ ε)) (y : Formalism.REAL.UJ ε) (T : Set (lieSp (conjInv H y))) :
    Set (Formalism.REAL.UJ ε) :=
  {g | ∃ x ∈ T, uMat g = uMat y * NormedSpace.exp (toMat (x : MatR n)) * uMat y⁻¹}
structure IsRiem (H : Subgroup (Formalism.REAL.UJ ε)) (y : Formalism.REAL.UJ ε) (R : Measure (Formalism.REAL.UJ ε)) : Prop where
  sfin : SigmaFinite R
  ne : R ≠ 0
  supp : R (H : Set (Formalism.REAL.UJ ε))ᶜ = 0
  cpt : ∀ s : Set (Formalism.REAL.UJ ε), IsCompact s → R s ≠ ⊤
  inv : ∀ h ∈ H, R.map (fun x => h * x) = R
  dens : ∀ S : Set (lieSp (conjInv H y)), MeasurableSet S → Bornology.IsBounded S →
    0 < (volume : Measure (lieSp (conjInv H y))) S → (volume : Measure (lieSp (conjInv H y))) (frontier S) = 0 →
    Tendsto (fun r : ℝ => R (expSetY H y (r • S)) / (volume : Measure (lieSp (conjInv H y))) (r • S)) (𝓝[>] 0) (𝓝 1)
def RiemHaar : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (H : Subgroup (Formalism.REAL.UJ ε)) (y : Formalism.REAL.UJ ε), IsClosed (H : Set (Formalism.REAL.UJ ε)) →
    ∃ R, IsRiem H y R
end Riem
end PI.IwaMeasEx.Gauge
end


