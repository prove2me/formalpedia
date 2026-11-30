-- Prove2me | solution 1 for GlobalTheory.Dict.RootsMove.ef_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:18:23.124552+00:00
-- url     : https://prove2.me/submissions/585936aa-ecbd-4766-b281-8dfdd0158403

import Mathlib
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Definitions.hex_fe.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RootsLevelPointsSameVacuumTranslates
import Theorems.hex_58.hex_18.Thm_GlobalTheory_SW_TensLat_EF_smul
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict GlobalTheory.Phase GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.RootsMove
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n g : ℕ} {H : Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {X : Data E r} {L : Lt E r}
namespace GlobalTheory.Dict.RootsMove
theorem _root_.solution (hL : SelfD X L) {mk : Dw.La →ₗ[𝓞 E] (Fin r → E)} (hmk : ∀ a, mk a ∈ L) {y d u : Fin r → E}
    {a : Dw.La} (ha : a ∈ Mfr l • (⊤ : Submodule (𝓞 E) Dw.La)) (hy : y - (l.M : E)⁻¹ • mk a ∈ L) (hd : d ∈ L)
    (hu : u ∈ L) {s : 𝓞 E} (hs : 1 - s ∈ Mfr l) (hsd : (s : E) • d = (l.M : E) • u) : ∃ c : ℤ, EF X y d = c := by
  obtain ⟨-, hself⟩ := hL
  have hint : ∀ x ∈ L, ∀ z ∈ L, ∃ k : ℤ, EF X x z = k := fun x hx z hz => (hself x).mp hx z hz
  have hM0 : (l.M : E) ≠ 0 := by
    have h3 := l.three_le
    exact_mod_cast (show l.M ≠ 0 by omega)
  have addL : ∀ v v' z, EF X (v + v') z = EF X v z + EF X v' z := fun v v' z => by
    change EFBil X (v + v') z = EFBil X v z + EFBil X v' z
    rw [LinearMap.map_add₂]
  have addR : ∀ v z z', EF X v (z + z') = EF X v z + EF X v z' := fun v z z' => by
    change EFBil X v (z + z') = EFBil X v z + EFBil X v z'
    rw [LinearMap.map_add]
  have hs' : 1 - s ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) := hs
  obtain ⟨p, hp, hpt⟩ := (Ideal.mem_map_iff_of_surjective (H.bar : 𝓞 E →+* 𝓞 E) H.bar.surjective).mp hs'
  have hpt' : H.bar p = 1 - s := hpt
  have hccp : cc (p : E) = 1 - (s : E) := by
    have hb := H.bar_eq p
    rw [hpt'] at hb
    change IsCMField.complexConj E (p : E) = _
    rw [← hb]
    push_cast
    rfl
  have hpa : p • a ∈ (Ideal.span {(l.M : 𝓞 E)}) • (⊤ : Submodule (𝓞 E) Dw.La) := by
    rw [← l.prod, Submodule.mul_smul]
    exact Submodule.smul_mem_smul hp ha
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hpa
  obtain ⟨a', -, ha'⟩ := hpa
  have e3 : (p : E) • ((l.M : E)⁻¹ • mk a) = mk a' := by
    have h1 : (p : E) • mk a = mk (p • a) := by
      rw [LinearMap.map_smul]
      exact algebraMap_smul E p (mk a)
    have h2 : mk ((l.M : 𝓞 E) • a') = (l.M : E) • mk a' := by
      rw [LinearMap.map_smul, ← algebraMap_smul E (l.M : 𝓞 E) (mk a'), map_natCast]
    rw [smul_comm, h1, ← ha', h2, smul_smul, inv_mul_cancel₀ hM0, one_smul]
  have hccM : cc ((l.M : E)⁻¹) = (l.M : E)⁻¹ := by
    change IsCMField.complexConj E ((l.M : E)⁻¹) = _
    rw [map_inv₀, map_natCast]
  have split1 : EF X y d = EF X (y - (l.M : E)⁻¹ • mk a) d + EF X ((l.M : E)⁻¹ • mk a) d := by
    rw [← addL, sub_add_cancel]
  have split2 : EF X ((l.M : E)⁻¹ • mk a) d =
      EF X ((l.M : E)⁻¹ • mk a) ((s : E) • d) + EF X ((l.M : E)⁻¹ • mk a) ((1 - (s : E)) • d) := by
    rw [← addR, ← add_smul, add_sub_cancel, one_smul]
  have t2 : EF X ((l.M : E)⁻¹ • mk a) ((s : E) • d) = EF X (mk a) u := by
    rw [hsd, TensLat.EF_smul X, hccM, smul_smul, inv_mul_cancel₀ hM0, one_smul]
  have t3 : EF X ((l.M : E)⁻¹ • mk a) ((1 - (s : E)) • d) = EF X (mk a') d := by
    rw [← hccp, ← TensLat.EF_smul X, e3]
  obtain ⟨k1, hk1⟩ := hint _ hy d hd
  obtain ⟨k2, hk2⟩ := hint _ (hmk a) u hu
  obtain ⟨k3, hk3⟩ := hint _ (hmk a') d hd
  refine ⟨k1 + k2 + k3, ?_⟩
  rw [split1, split2, t2, t3, hk1, hk2, hk3]
  push_cast
  ring
end GlobalTheory.Dict.RootsMove
