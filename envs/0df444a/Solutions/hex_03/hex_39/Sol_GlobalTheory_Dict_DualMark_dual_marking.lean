-- Prove2me | solution 1 for GlobalTheory.Dict.DualMark.dual_marking
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:28:55.828806+00:00
-- url     : https://prove2.me/submissions/479d60da-f1de-4989-89fa-266d746739b9

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Theorems.hex_f4.hex_87.Thm_GlobalTheory_Dict_DualMark_map_mem
import Theorems.hex_b3.hex_30.Thm_GlobalTheory_Dict_DualMark_exists_dual
import Theorems.hex_d0.hex_98.Thm_GlobalTheory_Dict_DualMark_mem_of_dual_mem
import Theorems.hex_c0.hex_8a.Thm_GlobalTheory_Dict_DualMark_exists_dual_sub_mem
import Theorems.hex_12.hex_c4.Thm_GlobalTheory_Dict_DualMark_mark_eq_of_dual
import Theorems.hex_03.hex_b8.Thm_GlobalTheory_Dict_DualMark_exists_form
import Theorems.hex_7e.hex_52.Thm_GlobalTheory_Dict_DualMark_prod_le
import Theorems.hex_e7.hex_68.Thm_GlobalTheory_Dict_DualMark_level_ne
import Theorems.hex_e6.hex_4f.Thm_GlobalTheory_Dict_DualMark_isDual_iff
import Theorems.hex_86.hex_9a.Thm_GlobalTheory_Dict_DualMark_conj_half
import Theorems.hex_38.hex_2c.Thm_GlobalTheory_Dict_DualMark_exists_roots
import Theorems.hex_1b.hex_4f.Thm_GlobalTheory_Dict_DualMark_isMark_map
import Theorems.hex_83.hex_0b.Thm_GlobalTheory_Dict_DualMark_isDual_map
import Theorems.hex_8d.hex_3f.Thm_GlobalTheory_Dict_DualMark_exists_eq_comp
import Theorems.hex_d4.hex_69.Thm_GlobalTheory_LevelPairing_bar_bar
import Theorems.hex_00.hex_c2.Thm_GlobalTheory_LevelPairing_bar_mem_Mb
import Theorems.hex_dc.hex_3d.Thm_GlobalTheory_LevelPairing_cSep_spec
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.DualMark
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {H : Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {X : Data E r} {L : Lt E r}
namespace GlobalTheory.Dict.DualMark
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (r : ℕ) (X : Data E r) (L : Lt E r) (mk : Dw.La →ₗ[𝓞 E] (Fin r → E)) (ζ : ℂ), SelfD X L → IsMark l L mk → IsPrimitiveRoot ζ l.M → (∃ δ : Dw.La →ₗ[𝓞 E] (Fin r → E), IsDual X l ζ L mk δ) ∧ (∀ δ : Dw.La →ₗ[𝓞 E] (Fin r → E), IsDual X l ζ L mk δ → L ≤ LinearMap.range δ ⊔ Mfr l • L ∧ (∀ a, δ a ∈ Mfr l • L ↔ a ∈ Mfr l • (⊤ : Submodule (𝓞 E) Dw.La)) ∧ (∀ ga : GL (Fin r) E, IsUn X ga → IsMark l (mapL ga L) (mvMap ga mk) ∧ IsDual X l ζ (mapL ga L) (mvMap ga mk) (mvMap ga δ)) ∧ ∀ mk' δ' : Dw.La →ₗ[𝓞 E] (Fin r → E), IsMark l L mk' → IsDual X l ζ L mk' δ' → (∀ a, δ a - δ' a ∈ Mfr l • L) → ∀ a ∈ Mfr l • (⊤ : Submodule (𝓞 E) Dw.La), ∃ u ∈ L, mk a = mk' a + l.M • u) ∧ conjI (Mfr l) = l.Mb ∧ Mfr l * l.Mb = Ideal.span {(l.M : 𝓞 E)} ∧ ∀ n N : ℕ, 0 < N → ∃ Y : (Fin n → LevQ Dw l) → Matrix (Fin n) (Fin r) E, IsRoots l L mk N Y := by
  intro E _ _ _ H Dw l r X L mk ζ hL hmk hζ
  have hm := level_ne l
  obtain ⟨k, -, hk, rfl⟩ := (Complex.isPrimitiveRoot_iff ζ l.M hm).1 hζ
  have hk' : IsCoprime (l.M : ℤ) (k : ℤ) := Nat.isCoprime_iff_coprime.2 hk.symm
  obtain ⟨B, hB, aB, sB, hE⟩ := exists_form H hL
  obtain ⟨mk, rfl⟩ := exists_eq_comp hmk.mem
  obtain ⟨hc, hc1⟩ := LevelPairing.cSep_spec l
  have hIJ := prod_le l
  have hMM : (l.M : 𝓞 E) ∈ l.Mb * Mfr l := l.prod.ge (Ideal.subset_span rfl)
  have hmI : (l.M : 𝓞 E) ∈ Mfr l := Ideal.mul_le_right hMM
  have hmJ : (l.M : 𝓞 E) ∈ l.Mb := Ideal.mul_le_left hMM
  let s : 𝓞 E →+* 𝓞 E := H.bar
  have hss : ∀ a, s (s a) = a := LevelPairing.bar_bar H
  have hs : ∀ a ∈ Mfr l, s a ∈ l.Mb := fun a => LevelPairing.bar_mem_Mb
  have hs' : ∀ a ∈ l.Mb, s a ∈ Mfr l := fun a => Ideal.mem_map_of_mem s
  have aB' : ∀ (a : 𝓞 E) x y, B (a • x) y = B x (s a • y) := aB
  have aC : ∀ (a : 𝓞 E) x y, Dw.EF (a • x) y = Dw.EF x (s a • y) := Dw.adj
  have inj : ∀ a ∈ Mfr l • (⊤ : Submodule (𝓞 E) Dw.La), (∃ u, mk a = l.M • u) → ∃ b, a = l.M • b := by
    rintro a ha ⟨u, hu⟩
    exact hmk.inj a ha ⟨u, u.2, congrArg Subtype.val hu⟩
  have surj : ∀ v ∈ Mfr l • (⊤ : Submodule (𝓞 E) L),
      ∃ a ∈ Mfr l • (⊤ : Submodule (𝓞 E) Dw.La), ∃ u, v = mk a + l.M • u := by
    intro v hv
    obtain ⟨a, ha, u, hu, h⟩ := hmk.surj v ((Submodule.mem_smul_top_iff _ _ _).1 hv)
    exact ⟨a, ha, ⟨u, hu⟩, Subtype.ext h⟩
  haveI : Module.Finite (𝓞 E) L := Module.Finite.iff_fg.2 hL.1
  haveI : Module.FinitePresentation (𝓞 E) L := Module.finitePresentation_of_finite _ _
  haveI : Module.Projective (𝓞 E) L := Module.Flat.projective_of_finitePresentation
  refine ⟨?_, fun δ hδ => ?_, conj_half l, by rw [mul_comm]; exact l.prod, exists_roots l mk⟩
  · obtain ⟨δ, hδ⟩ := exists_dual hIJ hmJ hc hc1 hB aB' aC mk inj surj k
    exact ⟨_, (isDual_iff hE k mk δ).2 hδ⟩
  obtain ⟨δ, rfl⟩ := exists_eq_comp hδ.mem
  have h := (isDual_iff hE k mk δ).1 hδ
  have hsu := exists_dual_sub_mem hm hmI hss hs' hc hc1 hB Dw.unimod aB' aC hk' surj h
  refine ⟨fun v hv => ?_, fun a => ?_, fun ga hg => ⟨isMark_map hmk ga, isDual_map hδ hg⟩,
    fun mk' δ' hmk' hδ' hd a ha => ?_⟩
  · obtain ⟨x, hx⟩ := hsu ⟨v, hv⟩
    exact Submodule.mem_sup.2 ⟨_, ⟨x, rfl⟩, _, (Submodule.mem_smul_top_iff _ _ _).1 hx, add_sub_cancel _ _⟩
  · refine (Submodule.mem_smul_top_iff (Mfr l) L (δ a)).symm.trans ⟨fun hx => ?_, map_mem δ⟩
    exact mem_of_dual_mem hIJ hm hmI hss hs hs' hc hc1 Dw.unimod aB' aC hk' h hx
  · obtain ⟨mk', rfl⟩ := exists_eq_comp hmk'.mem
    obtain ⟨δ', rfl⟩ := exists_eq_comp hδ'.mem
    obtain ⟨u, hu⟩ := mark_eq_of_dual hIJ hm hs hB aB' sB h ((isDual_iff hE k mk' δ').1 hδ') hsu
      (fun x => (Submodule.mem_smul_top_iff _ _ _).2 (hd x)) ha
    exact ⟨u, u.2, congrArg Subtype.val (sub_eq_iff_eq_add'.1 hu)⟩
end GlobalTheory.Dict.DualMark
