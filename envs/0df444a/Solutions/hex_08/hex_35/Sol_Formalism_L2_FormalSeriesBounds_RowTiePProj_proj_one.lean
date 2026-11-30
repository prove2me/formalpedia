-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePProj.proj_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:45:21.618949+00:00
-- url     : https://prove2.me/submissions/9651f88b-8c75-445a-96c8-9002554f150d

import Definitions.hex_b8.hex_2e.Def_Formalism_LocalToGlobal_CharacterGerms_EndomorphismLimitIntegral
import Definitions.hex_11.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFB
import Theorems.hex_15.hex_17.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_sq_cong
import Theorems.hex_f6.hex_b8.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_tends_pow_one
import Theorems.hex_89.hex_60.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_tends_of_endomorphism_limit
import Theorems.hex_1b.hex_36.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_tendsS_of_small
import Theorems.hex_6b.hex_3b.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_linAct_tends
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_e0.hex_fe.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_comp1
import Theorems.hex_fc.hex_be.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_unique
import Theorems.hex_2a.hex_a6.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Tends_unique
import Theorems.hex_4a.hex_99.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_const_of_lim
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePProj
open PartialDerivEval RowTiePE0
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.RowTiePProj
theorem _root_.solution (hL : LSmallSt) (hLie : ProjLieSt) (Y : FBChart C V O dd) {d : ℕ} [NeZero d]
    {I : Fin 2 → Type} [∀ g, Fintype (I g)] (p : PairData Y d I) (g : Fin 2) (ε : O)
    (hε : ∃ y, ε * ε - ε = (V.l : O) * y) (hε1 : ∀ a, V.MM (p.em g a ε - 1))
    (hεx : ∀ x : O, (∀ a, V.MM (p.em g a x)) → ∃ y, ε * x = (V.l : O) * y) (e : Pt C 1 dd)
    (he : ∀ (N : ℕ) i μ, ∃ n0 : ℕ, ∀ n ≥ n0,
      V.Ge N (MvPowerSeries.coeff μ (e i) - MvPowerSeries.coeff μ (Y.B.A.act (ε ^ V.l ^ n) i))) :
    (∀ i, MvPowerSeries.constantCoeff (e i) = 0) ∧ comp1 e e = e ∧
      (∀ a, comp1 e (Y.B.A.act a) = comp1 (Y.B.A.act a) e) ∧
      (∀ c, linAct e (p.u g c) = p.u g c) ∧
      (∀ v : Fin dd → C, ∃ b : I g → C, linAct e v = ∑ c, b c • p.u g c) := by
  have hT := tends_of_endomorphism_limit Y he
  have e0 : ∀ i, constantCoeff (e i) = 0 := const_of_lim Y hT
  have act0 : ∀ x i, constantCoeff (Y.B.A.act x i) = 0 := Y.B.A.const
  refine ⟨e0, ?_, ?_, ?_, hLie _ V O dd Y d I p g ε hε hε1 hεx e he⟩
  ·
    funext i
    have L := TendsS.comp1 (φ := fun n => Y.B.A.act (ε ^ V.l ^ n)) (b := fun n => Y.B.A.act (ε ^ V.l ^ n))
      (fun n => act0 _) e0 hT hT i
    have R := tendsS_of_small hL Y (x := fun n => ε ^ V.l ^ n * ε ^ V.l ^ n) (sq_cong hε) hT i
    have eq : (fun n => comp1 (Y.B.A.act (ε ^ V.l ^ n)) (Y.B.A.act (ε ^ V.l ^ n)) i) =
        fun n => Y.B.A.act (ε ^ V.l ^ n * ε ^ V.l ^ n) i := funext fun n => by rw [Y.B.A.mul_act]
    rw [eq] at L
    exact L.unique R
  ·
    intro a
    funext i
    have L := TendsS.comp1 (φ := fun n => Y.B.A.act (ε ^ V.l ^ n)) (b := fun _ => Y.B.A.act a)
      (fun _ => act0 a) (act0 a) hT (fun _ => TendsS.const _) i
    have R := TendsS.comp1 (φ := fun _ => Y.B.A.act a) (b := fun n => Y.B.A.act (ε ^ V.l ^ n))
      (fun n => act0 _) e0 (fun _ => TendsS.const _) hT i
    have eq : (fun n => comp1 (Y.B.A.act (ε ^ V.l ^ n)) (Y.B.A.act a) i) =
        fun n => comp1 (Y.B.A.act a) (Y.B.A.act (ε ^ V.l ^ n)) i := funext fun n => by
      rw [← Y.B.A.mul_act, ← Y.B.A.mul_act, mul_comm]
    rw [eq] at L
    exact L.unique R
  ·
    intro c
    funext i
    have L := linAct_tends hT (p.u g c) i
    have eq : (fun n => linAct (Y.B.A.act (ε ^ V.l ^ n)) (p.u g c) i) =
        fun n => (p.em g (p.ty g c) ε) ^ V.l ^ n * p.u g c i := funext fun n => by
      rw [p.u_eig, map_pow]; rfl
    rw [eq] at L
    have R := (tends_pow_one (hε1 (p.ty g c))).mul (tends_const (V := V) (p.u g c i))
    rw [one_mul] at R
    exact L.unique R
end Formalism.L2.FormalSeriesBounds.RowTiePProj
