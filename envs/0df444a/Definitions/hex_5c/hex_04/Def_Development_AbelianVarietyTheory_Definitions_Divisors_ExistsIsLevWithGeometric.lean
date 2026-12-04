-- Prove2me | Definitions.hex_5c.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLevWithGeometric
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLevWithGeometric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T20:58:23.085163+00:00
-- url     : https://prove2.me/theorems/5c044f5c-3492-5241-a80d-4bfba0058aa6
-- title:
--   Exists Is Lev With Geometric
-- statement:
--   Definitions and structural lemmas for Exists Is Lev With Geometric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsLevWithGeometric.lean

import Mathlib
import Definitions.hex_08.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FullLinearLevelCoverBaseChangeTorsor
import Definitions.hex_61.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalWeilPairingPullbackExistsUnique
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConnectionLinearInSection
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
namespace GlobalTheory.ThetaConst
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.EtaForm
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
def halfPt (k : ℕ) {S : Type} [CommRing S] (x0 : Sp S ⟶ Xo.X) (a : Dw.La) : ptO Xo x0 ⟶ Xo.univ.t.G :=
  levPt Xo x0 a ^ (l.M / k)
def IsLevWith (k : ℕ) {S : Type} [CommRing S] (ζ : Sˣ) (x0 : Sp S ⟶ Xo.X)
    (ev : LatMod Dw k → (ptO Xo x0 ⟶ Xo.univ.t.G)) : Prop :=
  IsFullLev Xo k x0 ev ∧
    (∀ a ∈ (Mfr l • ⊤ : Submodule (𝓞 E) Dw.La), ev (Submodule.Quotient.mk a) = halfPt Xo k x0 a) ∧
    ∀ a b : Dw.La, WeilIs Xo.univ.t.G Xo.univ.t.PP.L k (ev (Submodule.Quotient.mk a)) (ev (Submodule.Quotient.mk b))
      (unitOn (ζ ^ Dw.EF a b))
theorem isPrimitiveRoot_zetaM : IsPrimitiveRoot (zetaM c) l.M := by
  have hM : 0 < l.M := by have := l.three_le; omega
  have hM' : 0 < l.M' := Nat.lcm_pos hM l.A_pos
  have h0 : IsPrimitiveRoot (⟨zeta l.M', c.zeta_mem⟩ : c.F) l.M' :=
    IsPrimitiveRoot.of_map_of_injective (f := c.F.val) (Complex.isPrimitiveRoot_exp _ hM'.ne') Subtype.val_injective
  exact h0.pow hM' (Nat.div_mul_cancel (Nat.dvd_lcm_left l.M l.A)).symm
def rootOn (k : ℕ) (S : Type) [CommRing S] [Algebra c.F S] : Sˣ :=
  Units.map (algebraMap c.F S : c.F →* S)
    (Units.mk0 (zetaM c ^ (l.M / k))
      (pow_ne_zero _ ((isPrimitiveRoot_zetaM c).ne_zero (by have := l.three_le; omega))))
def IsLevOf (k : ℕ) {S : Type} [CommRing S] [Algebra c.F S] (x0 : Sp S ⟶ Xo.X)
    (ev : LatMod Dw k → (ptO Xo x0 ⟶ Xo.univ.t.G)) : Prop :=
  k ∣ l.M ∧ IsLevWith Xo k (rootOn c k S) x0 ev
end GlobalTheory.ThetaConst


