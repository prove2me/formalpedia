-- Prove2me | solution 2 for OAI.BalancedTransport.Effectivity.computable_foldl
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T05:36:28.111469+00:00
-- url     : https://prove2.me/submissions/10c2ddac-240d-456b-8c62-7d1ac71088ec

-- Generated from openai/math@1581d4c lean/OAI/MathematicalPhysics/NavierStokes/BalancedTransport/NumericPrograms.lean:L8-L32
-- (upload_full_project.md Phase 4): solution for node OAI.BalancedTransport.Effectivity.computable_foldl. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_24.hex_5e.Def_BalancedThreeStack
import Definitions.hex_2b.hex_cf.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FlatBounds
import Definitions.hex_72.hex_9d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveArithmetic
import Definitions.hex_c2.hex_e0.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RationalAlgorithms
import Definitions.hex_d6.hex_3a.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveExp
import Definitions.hex_66.hex_4e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RecorderRules
import Definitions.hex_fe.hex_9e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_PrefixCoding
import Definitions.hex_f0.hex_d4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_BoxCoding
import Definitions.hex_b2.hex_18.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Work
import Definitions.hex_23.hex_43.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_TimeRegularity
import Definitions.hex_2a.hex_63.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FieldBounds
import Definitions.hex_1d.hex_b4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_CompactFamilies
import Definitions.hex_93.hex_f1.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ResidualRegularity
import Definitions.hex_7d.hex_ed.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RhoAlgorithms
import Definitions.hex_ed.hex_de.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveLog
import Definitions.hex_b8.hex_1b.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericPrograms

-- ---- from OAI.MathematicalPhysics.NavierStokes.BalancedTransport.NumericPrograms ----
namespace OAI

noncomputable section
namespace BalancedTransport.Effectivity

lemma computable_foldl {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    [Inhabited β] {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable (fun a => (f a).foldl (fun s b => h a (s,b)) (g a)) := by
  have hc : Computable (fun a => Nat.rec (motive := fun _ => σ) (g a)
      (fun j v => h a (v, (f a).getD j default)) (f a).length) :=
    Computable.nat_rec (Computable.list_length.comp hf) hg
      (hh.comp Computable.fst ((Computable.snd.comp Computable.snd).pair
        ((Primrec.list_getD default).to_comp.comp (hf.comp Computable.fst)
          (Computable.fst.comp Computable.snd)))).to₂
  apply hc.of_eq
  intro a
  have he (n : ℕ) (hn : n ≤ (f a).length) : Nat.rec (motive := fun _ => σ) (g a)
      (fun j v => h a (v, (f a).getD j default)) n =
      ((f a).take n).foldl (fun s b => h a (s,b)) (g a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hl : n < (f a).length := by omega
      change h a (Nat.rec (motive := fun _ => σ) (g a)
        (fun j v => h a (v, (f a).getD j default)) n, (f a).getD n default) = _
      rw [ih (by omega), List.take_succ_eq_append_getElem hl,
        List.foldl_concat]
      rw [List.getD_eq_getElem _ _ hl]
  simpa using he (f a).length le_rfl

end BalancedTransport.Effectivity
end

noncomputable section
namespace BalancedTransport.Effectivity.NumericOp

end BalancedTransport.Effectivity.NumericOp
end

end OAI

-- ---- platform node ----
open OAI OAI.BalancedTransport OAI.BalancedTransport.Effectivity


theorem solution : type_of% @_root_.OAI.BalancedTransport.Effectivity.computable_foldl := @_root_.OAI.BalancedTransport.Effectivity.computable_foldl
