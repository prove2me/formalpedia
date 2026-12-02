-- Prove2me | Definitions.hex_6f.hex_f9.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ReadsRootsFinZero
-- name    : Development_AutomorphicSpectrum_Statements_GeometryStatements_ReadsRootsFinZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T09:38:38.467567+00:00
-- url     : https://prove2.me/theorems/6ff931d3-d3c5-53ae-a145-d18d72f50481
-- title:
--   Reads Roots Fin Zero
-- statement:
--   Definitions and structural lemmas for Reads Roots Fin Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/ReadsRootsFinZero.lean

import Mathlib
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_6b.hex_5c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjEmbRtOfNe
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Small
open MvPolynomial NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj (Rul Ix ex sec ramOverZ)
open GlobalTheory.CompanionTheory.Ar.Ref (pjSys UnifAll)
def htExp (p : ℕ) : ℝ := if p = 2 then 2 else 1 / ((p : ℝ) - 1)
def latExp (E : Type) [Field E] [NumberField E] (S : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ S then htExp p + (padicValInt p (discr E) : ℝ) / Module.finrank ℚ E else 0
def IsNormOfVal (p e : ℕ) (m : EReal) (r x : ℝ) : Prop :=
  ∀ s : ℝ, (m ≤ ((e * s : ℝ) : EReal) → (p : ℝ) ^ (-s) * r ≤ x) ∧
    (((e * s : ℝ) : EReal) ≤ m → x ≤ (p : ℝ) ^ (-s) * r)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {RM : Top.RootModel (CMType H) (D.p + D.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))} {Fx : FixedData Y Sys}
  {Or : RootOrigin Y S RM Fx}
def ReadsSecFin (Fr : GenFrame Or) {p : ℕ} [Fact p.Prime] (z : (Σ k, RM.ι k) → PadicAlgCl p)
    {la : HeightOneSpectrum (𝓞 c.F)} (x : (pjSys Xo c).Pt la) (t : Ix D → ℝ) : Prop :=
  ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), ∀ f ∈ sec Xo c a n, ∃ v : PadicAlgCl p, HasVal RM.y 0 (Fr.rd f) z v ∧
    IsNormOfVal p (ramOverZ la) ((pjSys Xo c).val x f) (∏ j, t j ^ ex D a n j) ‖v‖
def ReadsRootsFin (Or : RootOrigin Y S RM Fx) {p : ℕ} [Fact p.Prime] (z : (Σ k, RM.ι k) → PadicAlgCl p)
    (t : Ix D → ℝ) (θ : ℝ) : Prop :=
  ∀ ρ : RootIx D, ∃ w : PadicAlgCl p, HasVal RM.y (RM.xdeg ρ) (Or.e ρ)⁻¹ z w ∧ w ≠ 0 ∧
    |Real.log (supMet (RM.xdeg ρ) z) - Real.log (‖w‖ / t (rootFrameIx D ρ) ^ HodgeCpt.rootSgn D ρ)| ≤
      θ * Real.log p
def ReadFinSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsGalois ℚ E] (H : Host E) (D : Datum H) (l : Level H)
    (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ)
    (RM : Top.RootModel (CMType H) (D.p + D.q))
    (Sys : PB.AnSys (Top.dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))) (Fx : FixedData Y Sys)
    (Or : RootOrigin Y S RM Fx) (Fr : GenFrame Or),
    UnifAll Xo c → (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E → p ∈ S) → (∀ p ∈ S, HT.HTFree Or.𝔐 p) →
    ∃ u : MRing RM.ι, IsFormOff (mCoordIdeal RM.y) u ∧
      ∀ (p : ℕ) [Fact p.Prime], ∀ z ∈ algPts p (mCoordIdeal RM.y), aeval z u ≠ 0 →
        ∃ (la : HeightOneSpectrum (𝓞 c.F)) (x : (pjSys Xo c).Pt la) (t : Ix D → ℝ),
          (p : 𝓞 c.F) ∈ la.asIdeal ∧ (∀ j, 0 < t j) ∧ ReadsSecFin Fr z x t ∧ ReadsRootsFin Or z t (latExp E S p)
example : htExp 2 = 2 ∧ htExp 3 = 1 / 2 := by
  constructor <;> norm_num [htExp]
example (E : Type) [Field E] [NumberField E] :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E → p ∈ (discr E).natAbs.primeFactors := fun _ hp h =>
  Nat.mem_primeFactors.2 ⟨hp, Int.natCast_dvd.1 h, Int.natAbs_ne_zero.2 (discr_ne_zero E)⟩
end GlobalTheory.CompanionTheory.Ar.Small


