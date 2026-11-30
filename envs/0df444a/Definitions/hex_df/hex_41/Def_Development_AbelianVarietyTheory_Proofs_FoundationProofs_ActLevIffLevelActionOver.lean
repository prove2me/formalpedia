-- Prove2me | Definitions.hex_df.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActLevIffLevelActionOver
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActLevIffLevelActionOver
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:32:23.07086+00:00
-- url     : https://prove2.me/theorems/df415e97-f340-5434-be3c-13e0313cceec
-- title:
--   Act Lev Iff Level Action Over
-- statement:
--   Definitions and structural lemmas for Act Lev Iff Level Action Over, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ActLevIffLevelActionOver.lean

import Mathlib
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_87.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LevelCarrying
import Definitions.hex_50.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelActionOverlapLeSourceChart
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompEqIdOfTwists
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_d2.hex_bd.Thm_GlobalTheory_Moduli_LevelAction_mem_of_modN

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
namespace GlobalTheory.LevelLawsCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms
section General
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
instance finite_levelMod : Finite (LevelMod Dw l) := by
  haveI := Dw.fin
  haveI : Module.Finite ℤ (LevelMod Dw l) := Module.Finite.trans (𝓞 E) _
  have hM : (l.M : ℤ) ≠ 0 := by have := l.three_le; omega
  apply Module.finite_of_fg_torsion
  intro q
  refine ⟨⟨(l.M : ℤ), mem_nonZeroDivisors_of_ne_zero hM⟩, ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ q
  change (l.M : ℤ) • (l.Mb • (⊤ : Submodule (𝓞 E) Dw.La)).mkQ a = 0
  rw [natCast_zsmul, ← map_nsmul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Moduli.LevelAction.mem_of_modN l ⟨a, rfl⟩)
instance finite_levelAut : Finite (LevelAut Dw l) :=
  Finite.of_injective (fun g : LevelAut Dw l => (g : LevelMod Dw l → LevelMod Dw l)) DFunLike.coe_injective
def Lifts (p : (Dw.La →ₗ[𝓞 E] Dw.La) × (Dw.La →ₗ[𝓞 E] Dw.La)) (g : LevelAut Dw l) : Prop :=
  (∀ a, (Submodule.Quotient.mk (p.1 a) : LevelMod Dw l) = g (Submodule.Quotient.mk a)) ∧
    ∀ a, Dw.ModN l.A (p.2 a - a)
section Laws
variable {G : Type} [Group G] (R : RelFam Xo c G)
abbrev reord {S : Type} [CommRing S] [Algebra c.F S] (g : G) (y y' : FrPt Xo c S) : Prop := R g S y y'
variable {R}
end Laws
def redMod (f : Dw.La →ₗ[𝓞 E] Dw.La) : LevelMod Dw l →ₗ[𝓞 E] LevelMod Dw l :=
  Submodule.mapQ _ _ f fun x hx => by
    refine Submodule.smul_induction_on hx (fun r hr y _ => ?_) fun y z hy hz => Submodule.add_mem _ hy hz
    rw [Submodule.mem_comap, map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
end General
section Record
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} (Xo : Moduli Dw l) (c : Coeff l)
def ActLevAll : Prop :=
  ∀ (G : Type) [Group G] (lev : G → (Dw.La →ₗ[𝓞 D.host.E] Dw.La) × (Dw.La →ₗ[𝓞 D.host.E] Dw.La))
    (e : G →* LevelAut Dw l), (∀ g, Lifts (lev g) (e g)) → ActLev (Xo := Xo) c lev
def ActLevMul : Prop :=
  ∀ (G : Type) [Group G] (lev : G → Dw.La →ₗ[𝓞 D.host.E] Dw.La),
    (∀ a, lev 1 a - a ∈ l.Mb • (⊤ : Submodule (𝓞 D.host.E) Dw.La)) →
    (∀ g h a, lev (g * h) a - lev g (lev h a) ∈ l.Mb • (⊤ : Submodule (𝓞 D.host.E) Dw.La)) →
    ActLev (Xo := Xo) c (fun g => (lev g, LinearMap.id))
end Record
end GlobalTheory.LevelLawsCompare


