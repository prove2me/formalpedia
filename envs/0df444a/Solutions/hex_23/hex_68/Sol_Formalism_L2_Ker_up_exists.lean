-- Prove2me | solution 1 for Formalism.L2.Ker.up_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:45:43.578568+00:00
-- url     : https://prove2.me/submissions/bd1eb288-27e1-48c5-b131-3e4a84597bee

import Mathlib
import Definitions.hex_c1.hex_9a.Def_Formalism_LocalToGlobal_KernelLattices_MatrixKernelDiamondCommutation
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_af.hex_58.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_MemGoodPrimesOfNoExceptional
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_28.hex_2d.Def_Formalism_LocalToGlobal_Columns_DecoOwed
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Theorems.hex_bd.hex_af.Thm_P2M_Formalism_L2_Ker_mem_localization_of_smul_mem__6538a4e135d8
import Theorems.hex_be.hex_e8.Thm_Formalism_L2_Ker_exists_f_one
import Theorems.hex_59.hex_58.Thm_Formalism_L2_Ker_f_sub
import Theorems.hex_6e.hex_f3.Thm_Formalism_L2_Ker_isUp_facts
import Theorems.hex_84.hex_8b.Thm_Formalism_L2_Ker_up_diff_mem
import Theorems.hex_98.hex_4e.Thm_Formalism_L2_Ker_inv_smul_q
import Theorems.hex_c2.hex_d4.Thm_Formalism_ELL_EulerSeries_exists_inv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e3.hex_e6.Thm_Formalism_HermitianLatticesTheory_neighbourConstruct_mem_inv
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_c6.hex_7e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_up
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable {a b : ℕ} {SG' : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Ker
theorem _root_.solution {d : Deco E a ST SG} {d' : Deco E b ST SG'} (hd : d.Ok) (hd' : d'.Ok) {P : ST} (hP' : MoveHyp ST SG' P) {q : 𝓞 E}
    (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2) {x : HomE E a b} (hC : PhiMid P q d d' x) :
    ∃ e' : Deco E b ST SG', e'.Ok ∧ Deco.IsUp P q d' e' ∧ PhiCond d e' x := by
  obtain ⟨c1, c2, c3⟩ := hC
  obtain ⟨e1, he1, hfe1⟩ := exists_f_one hd P
  have he1P : e1 ∈ d.at P.1 := le_locP _ _ he1
  have hqz : q • x e1 ∈ d'.at P.1 := by
    have := c2 (q • e1) (Submodule.smul_mem _ q he1P) (by
      rw [hd.f_smul P q e1 he1P, Ideal.Quotient.eq_zero_iff_mem.2 hq, zero_mul])
    rwa [LinearMap.map_smul_of_tower] at this
  have hfqz : d'.f P (q • x e1) = 1 := (c3 e1 he1P).trans hfe1
  obtain ⟨s, hs, hsz⟩ := (mem_locP P.1 _ _).1 hqz
  obtain ⟨t, p, hp, e⟩ := P.1.isMaximal.exists_inv hs
  obtain ⟨xW, hxWdef⟩ : ∃ xW, xW = (t * s) • (q • x e1) := ⟨_, rfl⟩
  have hxW : xW ∈ d'.N := by
    rw [hxWdef, mul_smul]
    exact Submodule.smul_mem _ t hsz
  have hmk : Ideal.Quotient.mk P.1.asIdeal (t * s) = 1 := by
    have h1 : t * s = 1 - p := by rw [← e]; ring
    rw [h1, map_sub, map_one, Ideal.Quotient.eq_zero_iff_mem.2 hp, sub_zero]
  have hfW : d'.f P xW = 1 := by
    rw [hxWdef, hd'.f_smul P _ _ hqz, hmk, hfqz, mul_one]
  have hup : Deco.IsUp P q d' (d'.up P q xW) := ⟨xW, hxW, hfW, rfl⟩
  obtain ⟨u1, u2, u3⟩ := isUp_facts hd' hP' hq hq2 hup
  have hOk := hd'.up P hP' hq hq2 hxW hfW
  have hvm := (up_diff_mem hd' hP' hq hq2 hxW hfW).1
  have hpz : p • x e1 ∈ d'.at P.1 := by
    obtain ⟨a', ha', r, hr, har⟩ := exists_inv_unif P.1 hq hq2
    obtain ⟨c, hc⟩ := neighbourConstruct_mem_inv.1 ha' p hp
    refine mem_localization_of_smul_mem' P.1 _ hr ?_
    have h1 : r • (p • x e1) = c • (q • x e1) := by
      rw [← algebraMap_smul E r, ← algebraMap_smul E p, ← algebraMap_smul E c, ← algebraMap_smul E q, smul_smul, smul_smul, ← har, hc]
      congr 1
      ring
    rw [h1]
    exact Submodule.smul_mem _ c hqz
  have hz : x e1 ∈ (d'.up P q xW).at P.1 := by
    have h1 : (algebraMap (𝓞 E) E q)⁻¹ • xW = (t * s) • x e1 := by
      rw [hxWdef, smul_comm, inv_smul_q hq2]
    have h2 : x e1 = (algebraMap (𝓞 E) E q)⁻¹ • xW + p • x e1 := by
      rw [h1, ← add_smul, e, one_smul]
    rw [h2]
    exact Submodule.add_mem _ hvm ((u1 _).1 hpz).1
  refine ⟨_, hOk, hup, fun Q y hy => ?_⟩
  by_cases hQ : Q = P
  · subst hQ
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (d.f Q y)
    have hce : c • e1 ∈ d.at Q.1 := Submodule.smul_mem _ c he1P
    have hx0 : x (y - c • e1) ∈ d'.at Q.1 := c2 _ (Submodule.sub_mem _ hy hce) (by
      rw [f_sub hd Q hy hce, hd.f_smul Q c e1 he1P, hfe1, mul_one, hc, sub_self])
    have hxy : x y ∈ (d'.up Q q xW).at Q.1 := by
      have h1 : x y = x (y - c • e1) + c • x e1 := by rw [map_sub, LinearMap.map_smul_of_tower, sub_add_cancel]
      rw [h1]
      exact Submodule.add_mem _ ((u1 _).1 hx0).1 (Submodule.smul_mem _ c hz)
    exact ⟨hxy, by rw [u2 _ hxy]; exact c3 y hy⟩
  · rw [(u3 Q hQ).1, (u3 Q hQ).2]
    exact c1 Q hQ y hy
end Formalism.L2.Ker
