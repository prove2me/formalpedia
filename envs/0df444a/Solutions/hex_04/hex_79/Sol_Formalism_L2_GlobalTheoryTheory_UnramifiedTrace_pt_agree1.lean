-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.pt_agree1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:29:35.043174+00:00
-- url     : https://prove2.me/submissions/6ea107bb-6634-4d6d-bad4-5c883b8b5545

import Definitions.hex_aa.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfSameTe
import Definitions.hex_d6.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_MulLatticeOne
import Theorems.hex_fe.hex_0b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_T_mem_Pv
import Theorems.hex_6c.hex_44.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_res_ne
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix
  Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 4000000
namespace Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
theorem _root_.solution (T : Forms0 D u) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls 0)
    (w1 : Fin (D.R.N 0) → D.host.E) (s1 : 𝓞 D.host.E)
    (hz1 : s1 • w1 ∈ Lk T.atT 0 (Nat.zero_le _) v c) (hs1 : s1 ∉ T.atT.Pv v) (y : (D.fm u).lk 0 v c)
    (hy1 : T.lv0.prk v c ⟨_, hz1⟩ = T.atT.res v s1 • y)
    (g1 g3 : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c)) (h1 : g1 y = 1) (h3 : g3 y = 1) :
    ∀ l ∈ clsCrd D u 0 (Nat.zero_le _) c, ∀ (e : 𝓞 D.host.E)
      (hY : (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • l + e • w1 ∈ Lk T.atT 0 (Nat.zero_le _) v c),
      g1 (T.lv0.prk v c ⟨_, hY⟩) = g3 (T.lv0.prk v c ⟨_, hY⟩) := by
  intro l hl e hY
  have hl' : s1 • l ∈ Lk T.atT 0 (Nat.zero_le _) v c := Submodule.mem_sup_left (Submodule.smul_mem _ _ hl)
  have hTl : (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • (s1 • l) ∈ Lk T.atT 0 (Nat.zero_le _) v c :=
    Submodule.smul_mem _ _ hl'
  have hTl0 : T.lv0.prk v c ⟨_, hTl⟩ = 0 :=
    (T.lv0.prk_ker v c _).2 (Submodule.smul_mem_smul (bwA_T_mem_Pv (D := D) (u := u) (A := T.atT) (v := v)) hl')
  have e0 : s1 • (⟨_, hY⟩ : ↥(Lk T.atT 0 (Nat.zero_le _) v c)) =
      (⟨_, hTl⟩ : ↥(Lk T.atT 0 (Nat.zero_le _) v c)) + e • (⟨_, hz1⟩ : ↥(Lk T.atT 0 (Nat.zero_le _) v c)) := by
    apply Subtype.ext
    show s1 • ((((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • l + e • w1) =
      (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • (s1 • l) + e • (s1 • w1)
    rw [smul_add, smul_comm s1 (((D.mem u).A.T : ℕ) : 𝓞 D.host.E), smul_comm s1 e]
  have hp : T.lv0.prk v c ⟨_, hY⟩ = T.atT.res v e • y := by
    have h := congrArg (T.lv0.prk v c) e0
    rw [T.lv0.prk_smul, map_add, T.lv0.prk_smul, hTl0, zero_add, hy1, smul_comm] at h
    exact smul_right_injective _ (res_ne T hs1) h
  rw [hp, map_smul, map_smul, h1, h3]
end Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
