-- Prove2me | solution 1 for GlobalTheory.Dict.MarkMove.datum_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:26:08.506363+00:00
-- url     : https://prove2.me/submissions/f7654303-aa41-420b-9bdc-ae233713ed6e

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_b5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsQuotEquiv
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_1f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CmHostUnitAddConjEqOne
import Theorems.hex_f2.hex_2a.Thm_GlobalTheory_DatumInverseCharacter_cHalf_mem
import Theorems.hex_b6.hex_95.Thm_GlobalTheory_DatumInverseCharacter_cSep_mem
import Theorems.hex_05.hex_aa.Thm_GlobalTheory_DatumInverseCharacter_dvd_left
import Theorems.hex_fd.hex_83.Thm_GlobalTheory_DatumInverseCharacter_dvd_of_modN
import Theorems.hex_a7.hex_52.Thm_GlobalTheory_DatumInverseCharacter_dvd_right
import Theorems.hex_39.hex_15.Thm_GlobalTheory_DatumInverseCharacter_exists_adjoint
import Theorems.hex_66.hex_8f.Thm_GlobalTheory_DatumInverseCharacter_exists_quot_equiv
import Theorems.hex_dc.hex_87.Thm_GlobalTheory_DatumInverseCharacter_half_prod
import Theorems.hex_07.hex_aa.Thm_GlobalTheory_DatumInverseCharacter_levRep_spec
import Theorems.hex_0d.hex_23.Thm_GlobalTheory_DatumInverseCharacter_modN_of_dvd
import Theorems.hex_d8.hex_e1.Thm_GlobalTheory_DatumInverseCharacter_qRep_spec
import Theorems.hex_c6.hex_26.Thm_GlobalTheory_DatumInverseCharacter_root_pow
import Theorems.hex_6c.hex_0d.Thm_GlobalTheory_DatumInverseCharacter_zpow_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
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
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.MarkMove
open GlobalTheory.DatumInverseCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {r g n : ℕ}
namespace GlobalTheory.Dict.MarkMove
theorem _root_.solution {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} (d : DeltaDat Xo c n)
    (hM : d.l₂.M = l.M * d.pd) (hb : d.l₂.Mb = l.Mb * d.I) (ph : (Fin n → LaJ Xo c d) → c.F)
    (ψ : (LaI Xo c d ≃ₗ[𝓞 E] LaI Xo c d) →* c.Fˣ) (x₀ : Fin n → LaJ Xo c d) (hpin : d.PhiPin ph ψ x₀)
    (f g' : Dw.La →ₗ[𝓞 E] Dw.La)
    (hg' : ∀ a, Dw.ModN d.l₂.M (g' (f a) - a) ∧ Dw.ModN d.l₂.M (f (g' a) - a))
    (hf1 : ∀ a, f a - a ∈ (l.Mb • ⊤ : Submodule (𝓞 E) Dw.La)) :
    ∃ (kI : LaI Xo c d ≃ₗ[𝓞 E] LaI Xo c d) (σq : LevQ Dw d.l₂ ≃ LevQ Dw d.l₂),
      (∀ a, σq (Submodule.Quotient.mk a) = Submodule.Quotient.mk (f a)) ∧
      ∀ (x0 : Fin n → Dw.La) (q : Fin n → LevQ Dw d.l₂),
        d.w x0 (fun b => σq.symm (q b)) = d.eF (((ψ kI)⁻¹ : c.Fˣ) : c.F) * d.w x0 q := by
  obtain ⟨-, -, hc, -, -, hφ⟩ := hpin
  have hM₂ : 0 < d.l₂.M := by have := d.l₂.three_le; omega
  have hM₁ : 0 < l.M := by have := l.three_le; omega
  have hpd : 0 < d.pd := Nat.pos_of_mul_pos_left (hM ▸ hM₂)
  have hIJ := half_prod hM hb
  have hspan : ∀ (l' : Geo.Tor.Level H), ((l'.M : ℕ) : 𝓞 E) ∈ l'.Mb * l'.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) := fun l' => by
    rw [l'.prod]; exact Ideal.mem_span_singleton_self _
  have hbI : d.l₂.Mb ≤ d.I := hb ▸ (Ideal.mul_le_inf.trans inf_le_right)
  have hbM : d.l₂.Mb ≤ l.Mb := hb ▸ (Ideal.mul_le_inf.trans inf_le_left)
  have hmb : ((d.l₂.M : ℕ) : 𝓞 E) ∈ d.l₂.Mb := (Ideal.mul_le_inf.trans inf_le_left) (hspan d.l₂)
  have hmJ : ((d.l₂.M : ℕ) : 𝓞 E) ∈ d.I.map (H.bar : 𝓞 E →+* 𝓞 E) :=
    Ideal.map_mono hbI ((Ideal.mul_le_inf.trans inf_le_right) (hspan d.l₂))
  obtain ⟨kI, hkI⟩ := exists_quot_equiv Dw (hbI hmb) f g' hg'
  obtain ⟨σ, hσ⟩ := exists_quot_equiv Dw hmb f g' hg'
  obtain ⟨fa, hfa⟩ := exists_adjoint Dw f
  obtain ⟨ga, hga⟩ := exists_adjoint Dw g'
  obtain ⟨kst, hkst⟩ := exists_quot_equiv Dw hmJ fa ga (fun a => by
    constructor
    · refine modN_of_dvd Dw hM₂ fun v => ?_
      rw [map_sub, LinearMap.sub_apply, hga, hfa, ← map_sub]
      exact dvd_of_modN Dw a (hg' v).2
    · refine modN_of_dvd Dw hM₂ fun v => ?_
      rw [map_sub, LinearMap.sub_apply, hfa, hga, ← map_sub]
      exact dvd_of_modN Dw a (hg' v).1)
  have hcm := cHalf_mem (H := H) d.I
  have hA : ∀ u v : Dw.La, (d.pd : ℤ) ∣ Dw.EF (qRep (kst (Submodule.Quotient.mk u))) (cHalf H d.I • v) -
      Dw.EF u (cHalf H d.I • f v) := by
    intro u v
    have h1 : qRep (kst (Submodule.Quotient.mk u)) - fa u ∈
        (d.I.map (H.bar : 𝓞 E →+* 𝓞 E) • ⊤ : Submodule (𝓞 E) Dw.La) := by
      rw [← Submodule.Quotient.eq, qRep_spec, hkst]
    have := dvd_left Dw hIJ hcm v h1
    rwa [map_sub, LinearMap.sub_apply, hfa, f.map_smul] at this
  have hB : ∀ u w w' : Dw.La, w - w' ∈ (d.I • ⊤ : Submodule (𝓞 E) Dw.La) →
      (d.pd : ℤ) ∣ Dw.EF u (cHalf H d.I • w) - Dw.EF u (cHalf H d.I • w') := by
    intro u w w' h
    have := dvd_right Dw hIJ hcm u h
    rwa [smul_sub, map_sub] at this
  have hph := hc kI kst (fun u v => by
    have h1 := hA u v
    have h2 := hB u (f v) (qRep (kI (Submodule.Quotient.mk v))) (by
      rw [← Submodule.Quotient.eq, qRep_spec, hkI])
    have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this)
  refine ⟨kI, σ.toEquiv, hσ, fun x0 q => ?_⟩
  have hq : ∀ b, f (levRep (σ.toEquiv.symm (q b))) - levRep (q b) ∈ (d.l₂.Mb • ⊤ : Submodule (𝓞 E) Dw.La) := by
    intro b
    rw [← Submodule.Quotient.eq, ← hσ, levRep_spec, levRep_spec]
    exact σ.apply_symm_apply _
  have hz : zetaM c ^ pairL (l := l) x0 (fun b => levRep (σ.toEquiv.symm (q b))) =
      zetaM c ^ pairL (l := l) x0 (fun b => levRep (q b)) := by
    refine zpow_congr hM₁ (root_pow c dvd_rfl) ?_
    unfold pairL
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun b _ => ?_
    rw [← map_sub, ← smul_sub]
    refine dvd_right Dw l.prod (cSep_mem l) _ ?_
    set a := levRep (σ.toEquiv.symm (q b))
    have h1 : f a - levRep (q b) ∈ (l.Mb • ⊤ : Submodule (𝓞 E) Dw.La) :=
      Submodule.smul_mono hbM le_rfl (hq b)
    have := sub_mem h1 (hf1 a)
    convert this using 1
    abel
  have hroot := root_pow d.c₂ (N := d.pd) (hM ▸ Dvd.intro_left _ rfl)
  have hδ : d.eF (d.φδ (fun b => σ.toEquiv.symm (q b))) =
      d.eF (((ψ kI)⁻¹ : c.Fˣ) : c.F) * d.eF (d.φδ q) := by
    rw [hφ, hφ, ← smul_eq_mul, smul_finsum,
      ← finsum_comp_equiv (Equiv.piCongrRight (fun _ : Fin n => kst.toEquiv))]
    refine finsum_congr fun x => ?_
    change d.eF (ph (fun b => kst (x b))) * _ ^ (∑ b, Dw.EF (qRep (kst (x b))) _) = _
    rw [hph, map_mul, smul_eq_mul, _root_.mul_assoc]
    congr 2
    refine zpow_congr hpd hroot ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun b _ => ?_
    have h1 := hA (qRep (x b)) (levRep (σ.toEquiv.symm (q b)))
    rw [qRep_spec] at h1
    have h2 := hB (qRep (x b)) _ _ (Submodule.smul_mono hbI le_rfl (hq b))
    have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this
  unfold DeltaDat.w
  rw [hz, map_mul, map_mul, hδ]
  ring
end GlobalTheory.Dict.MarkMove
