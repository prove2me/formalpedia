-- Prove2me | solution 1 for GlobalTheory.Dict.DualMark.exists_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:00:37.464453+00:00
-- url     : https://prove2.me/submissions/12b97012-d790-4570-9194-28459aeadeae

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Theorems.hex_c3.hex_ee.Thm_GlobalTheory_Dict_DualMark_smul_eq_nsmul
import Theorems.hex_f4.hex_87.Thm_GlobalTheory_Dict_DualMark_map_mem
import Theorems.hex_ad.hex_85.Thm_GlobalTheory_Dict_DualMark_exists_pow_le
import Theorems.hex_7e.hex_52.Thm_GlobalTheory_Dict_DualMark_prod_le
import Theorems.hex_e7.hex_68.Thm_GlobalTheory_Dict_DualMark_level_ne
import Theorems.hex_dc.hex_3d.Thm_GlobalTheory_LevelPairing_cSep_spec
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq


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
theorem _root_.solution (l : Geo.Tor.Level H) (mk : Dw.La →ₗ[𝓞 E] L) (n N : ℕ) (hN : 0 < N) :
    ∃ Y : (Fin n → LevQ Dw l) → Matrix (Fin n) (Fin r) E, IsRoots l L (L.subtype ∘ₗ mk) N Y := by
  have hK : Ideal.span {((2 * N : ℕ) : 𝓞 E)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]; omega
  haveI := Ideal.finiteQuotientOfFreeOfNeBot _ hK
  obtain ⟨t, j, ht, hj⟩ := exists_pow_le l.Mb (Ideal.span {((2 * N : ℕ) : 𝓞 E)})
  have hM : (l.M : E) ≠ 0 := by exact_mod_cast level_ne l
  have hc := LevelPairing.cSep_spec l
  have hmem : ∀ q : LevQ Dw l, cSep l • levRep q ∈ Mfr l • (⊤ : Submodule (𝓞 E) Dw.La) := fun q =>
    Submodule.smul_mem_smul hc.1 trivial
  have key : ∀ a ∈ l.Mb, ∀ q : LevQ Dw l, ∃ z : L,
      a • ((l.M : E)⁻¹ • (mk (cSep l • levRep q) : Fin r → E)) = z := fun a ha q => by
    obtain ⟨z, hz⟩ := smul_eq_nsmul (prod_le l) ha (map_mem mk (hmem q))
    refine ⟨z, ?_⟩
    rw [smul_comm, ← Submodule.coe_smul, hz, AddSubmonoidClass.coe_nsmul, ← Nat.cast_smul_eq_nsmul E,
      inv_smul_smul₀ hM]
  refine ⟨fun q => Matrix.of fun b => t • ((l.M : E)⁻¹ • (mk (cSep l • levRep (q b)) : Fin r → E)),
    fun q b => ⟨⟨_, hmem (q b), ?_, ?_⟩, j + 1, fun a ha => ?_⟩⟩
  · have h : (Submodule.Quotient.mk (levRep (q b)) : LevQ Dw l) = q b :=
      Classical.choose_spec (Submodule.Quotient.mk_surjective _ (q b))
    refine Eq.trans ((Submodule.Quotient.eq _).2 ?_) h
    have := Submodule.smul_mem_smul hc.2 (Submodule.mem_top (x := levRep (q b)))
    rwa [sub_smul, one_smul] at this
  · obtain ⟨z, hz⟩ := key _ ht (q b)
    rw [sub_smul, one_smul] at hz
    exact hz ▸ z.2
  · change ∃ u ∈ L, a • t • ((l.M : E)⁻¹ • (mk (cSep l • levRep (q b)) : Fin r → E)) = _
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) ?_
    · obtain ⟨z, hz⟩ := key y hy (q b)
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (hj x hx)
      refine ⟨w • z, L.smul_mem w z.2, ?_⟩
      rw [← mul_smul, mul_right_comm, mul_smul, hz, mul_comm x t, ← hw, mul_comm w, mul_smul,
        Nat.cast_smul_eq_nsmul]
    · rintro x y ⟨u, hu, h⟩ ⟨v, hv, h'⟩
      exact ⟨u + v, add_mem hu hv, by rw [add_smul, h, h', smul_add]⟩
end GlobalTheory.Dict.DualMark
