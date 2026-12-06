-- Prove2me | solution 1 for GlobalTheory.T.normalizedPullback_conjugate_translate_eq_translate_level
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:58:48.942562+00:00
-- url     : https://prove2.me/submissions/ee16f328-846e-4f6b-b86a-d1161726c94b

import Mathlib
import Definitions.hex_eb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalizedPullbackConjugateTranslateEqTranslateL
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_7a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalizedPullbackConjugateTranslateEqTranslateLStatement
import Theorems.hex_1e.hex_26.Thm_GlobalTheory_ConjPull_comp_act_natCast
import Theorems.hex_aa.hex_94.Thm_GlobalTheory_ConjPull_isVtOver_of_isNormPull
import Theorems.hex_74.hex_25.Thm_GlobalTheory_PullGenG_hasGen_pull
import Theorems.hex_e4.hex_de.Thm_GlobalTheory_TransPullEx_exists_isNormPull
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory
open ConjPull
theorem isVtOver_conj_pull_of_isTransPull : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (F : Type) [Field F] [IsAlgClosed F] (xF : Sp F ⟶ Xo.X) (α : 𝓞 E), α * star α = (l.M : 𝓞 E) → l.Mb = Ideal.span {star α} → ∀ (s : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L 1 (ptO Xo xF))) (b : ptO Xo xF ⟶ Xo.univ.t.G) (hh : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (l.M : ℤ) (ptO Xo xF))), b ≫ Xo.univ.t.act.act (star α) = 1 → IsTransPull Xo.univ.t.G Xo.univ.t.PP (Xo.univ.t.act.act α) l.M s b hh → ∃ Fs : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((l.M : ℤ) ^ 2) (ptO Xo xF)), IsNormPull Xo.univ.t.G Xo.univ.t.PP (Xo.univ.t.act.act (star α)) ((l.M : ℤ) ^ 2) (l.M : ℤ) hh Fs ∧ IsVtOver Xo.univ.t.G Xo.univ.t.PP l.M (KilledBy Xo (l.Mb ^ 2)) s (b ≫ Xo.univ.t.act.act α) Fs := by
  intro E _ _ _ H Dw l Xo c F _ _ xF α hα hMb s b hh hb h
  letI := H.starRing
  have := UnivPol.isLocallyNoetherian Xo
  have := Xo.univ.t.act.hom α
  have := Xo.univ.t.act.hom (star α)
  have hL := Xo.univ.t.PP.isLB
  have hα' : star α * star (star α) = (l.M : 𝓞 E) := by rw [star_star, mul_comm, hα]
  have hM : 0 < l.M := l.odd.pos
  have hg := PullGenG.hasGen_pull Xo.univ.t.PP Xo.univ.t.cub Xo.univ.t.act.toRingAct H.w0 (star α) l.M hα'
    (Xo.univ.t.adj (star α)) Xo.univ.t.prim l.M
  obtain ⟨β, hβ⟩ := hg.gen hL (K' := Fin 2) ![𝟙 Xo.univ.t.G.left, (Xo.univ.t.act.act (star α)).left]
    ![(l.M : ℤ) ^ 2, -(l.M : ℤ)] (by rw [pow_two, ← Nat.cast_mul]; rfl)
  obtain ⟨Fs, hFs⟩ := TransPullEx.exists_isNormPull Xo.univ.t.PP (Xo.univ.t.act.act (star α)) _ _ β hβ hh
  refine ⟨Fs, hFs, ?_⟩
  have hbM : b ^ l.M = 1 := by
    obtain ⟨_, -, hb', -⟩ := h
    exact hb'
  obtain ⟨-, I, -⟩ := Xo.univ.geom F xF (Spec.preimage (xF ≫ Xo.s)).hom (Spec.map_preimage _).symm
  obtain ⟨a, ha⟩ := (I.onto l.M hM b).1 hbM
  have hr : I.ev (l.M * l.M) a ^ l.M = b := (I.tower l.M l.M hM hM a).trans ha
  obtain ⟨t, ht⟩ : ∃ t : ptO Xo xF ⟶ Xo.univ.t.G, t ≫ Xo.univ.t.act.act (star α) = b :=
    ⟨I.ev (l.M * l.M) a ≫ Xo.univ.t.act.act α, by
      rw [Category.assoc, ← Xo.univ.t.act.mul, hα, comp_act_natCast, hr]⟩
  have hN : Xo.univ.t.act.act (star α) ≫ Xo.univ.t.act.act α = 𝟙 _ ^ l.M := by
    rw [← Xo.univ.t.act.mul, mul_comm, hα, ← comp_act_natCast Xo.univ.t.act, Category.id_comp]
  have htM : t ^ l.M = b ≫ Xo.univ.t.act.act α := by
    rw [← ht, Category.assoc, hN, MonObj.comp_pow, Category.comp_id]
  rw [← htM]
  refine isVtOver_of_isNormPull Xo.univ.t.PP _ _ l.M hN _ t (fun x hx => ?_) ?_ s hh Fs (ht.symm ▸ h) hFs
  · rw [hMb, Ideal.span_singleton_pow] at hx
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.1 hx
    have := Xo.univ.t.act.hom d
    rw [pow_two, Xo.univ.t.act.mul, Xo.univ.t.act.mul, Category.assoc, ← Category.assoc t, ht, ← Category.assoc, hb,
      MonObj.one_comp]
  · rw [pow_mul, htM, ← MonObj.pow_comp, hbM, MonObj.one_comp]
end GlobalTheory
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (F : Type) [Field F] [IsAlgClosed F] (xF : Sp F ⟶ Xo.X) (α : 𝓞 E), α * star α = (l.M : 𝓞 E) → l.Mb = Ideal.span {star α} → ∀ (s : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L 1 (ptO Xo xF))) (b : ptO Xo xF ⟶ Xo.univ.t.G) (hh : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (l.M : ℤ) (ptO Xo xF))), b ≫ Xo.univ.t.act.act (star α) = 1 → IsTransPull Xo.univ.t.G Xo.univ.t.PP (Xo.univ.t.act.act α) l.M s b hh → ∃ Fs : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((l.M : ℤ) ^ 2) (ptO Xo xF)), IsNormPull Xo.univ.t.G Xo.univ.t.PP (Xo.univ.t.act.act (star α)) ((l.M : ℤ) ^ 2) (l.M : ℤ) hh Fs ∧ IsVtOver Xo.univ.t.G Xo.univ.t.PP l.M (KilledBy Xo (l.Mb ^ 2)) s (b ≫ Xo.univ.t.act.act α) Fs := by
  first | exact @GlobalTheory.isVtOver_conj_pull_of_isTransPull | exact GlobalTheory.isVtOver_conj_pull_of_isTransPull | (intros; apply GlobalTheory.isVtOver_conj_pull_of_isTransPull <;> assumption)
