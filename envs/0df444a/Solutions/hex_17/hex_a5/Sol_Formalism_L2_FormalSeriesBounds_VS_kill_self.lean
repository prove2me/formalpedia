-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.kill_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:57:57.428276+00:00
-- url     : https://prove2.me/submissions/44379698-6c04-47a2-b1d7-c69ddf05a3d9

import Definitions.hex_9a.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsCg
import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Theorems.hex_a8.hex_27.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_act
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_6c.hex_e9.Thm_Formalism_L2_FormalSeriesBounds_VP_linAct_comp1
import Theorems.hex_32.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_VP_linAct_smul
import Theorems.hex_de.hex_ce.Thm_Formalism_L2_FormalSeriesBounds_VP_linAct_sum
import Theorems.hex_11.hex_fd.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_symm
import Theorems.hex_35.hex_ff.Thm_Formalism_L2_FormalSeriesBounds_VS_GImg_act
import Theorems.hex_fa.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_Van_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
variable (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o))
namespace Formalism.L2.FormalSeriesBounds.VS
theorem _root_.solution (hs : SelfSep Y p) (o : Orb) (φ : Pt C 1 dd) (hφ : ∀ i, MvPowerSeries.constantCoeff (φ i) = 0)
    (hcomm : ∀ a, comp1 φ (Y.B.A.act a) = comp1 (Y.B.A.act a) φ)
    (himg : ∀ v : Fin dd → C, ∃ b : I0 o → C, linAct φ v = ∑ c, b c • (p o).e c)
    (o' : Orb) (c' : I0 o') (ho : o' ≠ o) : linAct φ ((p o').e c') = 0 := by
  obtain ⟨b, hb⟩ := himg ((p o').e c')
  have h1 : ∀ a, linAct (Y.B.A.act a) (linAct φ ((p o').e c')) =
      (p o').em ((p o').ty0 c') a • linAct φ ((p o').e c') := by
    intro a
    rw [← VP.linAct_comp1 _ _ hφ, ← hcomm a, VP.linAct_comp1 _ _ (Y.B.A.const a), (p o').e_eig, VP.linAct_smul]
  have h2 : ∀ a, ∑ c, (b c * ((p o).em ((p o).ty0 c) a - (p o').em ((p o').ty0 c') a)) • (p o).e c = 0 := by
    intro a
    have h3 := h1 a
    rw [hb, VP.linAct_sum, Finset.smul_sum] at h3
    have h4 : ∀ c, linAct (Y.B.A.act a) (b c • (p o).e c) = (b c * (p o).em ((p o).ty0 c) a) • (p o).e c := by
      intro c
      rw [VP.linAct_smul, (p o).e_eig, smul_smul]
    rw [Finset.sum_congr rfl fun c _ => h4 c] at h3
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_smul, ← sub_smul]
    congr 1
    ring
  obtain ⟨W, -, hW⟩ := (p o).e_sat
  have hb0 : ∀ c, b c = 0 := by
    intro c
    obtain ⟨a, ha⟩ := hs (o, (p o).ty0 c) (o', (p o').ty0 c') (fun h => ho (Prod.mk.inj h).1.symm)
    have hne : (p o).em ((p o).ty0 c) a - (p o').em ((p o').ty0 c') a ≠ 0 := by
      intro h
      have h6 : V.v ((p o).em ((p o).ty0 c) a - (p o').em ((p o').ty0 c') a) = 0 := ha
      rw [h, V.v.map_zero] at h6
      exact WithTop.top_ne_zero h6
    have h7 : ∑ x, (∑ c'', (b c'' * ((p o).em ((p o).ty0 c'') a - (p o').em ((p o').ty0 c') a)) • (p o).e c'') x *
        W x c = 0 := by
      rw [h2 a]
      simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at h7
    rw [Finset.sum_comm] at h7
    have h8 : ∀ c'', ∑ x, b c'' * ((p o).em ((p o).ty0 c'') a - (p o').em ((p o').ty0 c') a) * (p o).e c'' x * W x c =
        if c'' = c then b c'' * ((p o).em ((p o).ty0 c'') a - (p o').em ((p o').ty0 c') a) else 0 := by
      intro c''
      have := hW c'' c
      simp only [mul_assoc]
      rw [← Finset.mul_sum, ← Finset.mul_sum, this]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun c'' _ => h8 c'', Finset.sum_ite_eq'] at h7
    simp only [Finset.mem_univ, if_true] at h7
    exact (mul_eq_zero.1 h7).resolve_right hne
  rw [hb]
  exact Finset.sum_eq_zero fun c _ => by rw [hb0 c, zero_smul]
end Formalism.L2.FormalSeriesBounds.VS
