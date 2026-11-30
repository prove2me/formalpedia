-- Prove2me | solution 1 for LateralTheory.EWeil.Gys.LV.GluePf.glue_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:39:07.20928+00:00
-- url     : https://prove2.me/submissions/24ba0db4-4164-47a3-9b54-a2635cb5ac4a

import Definitions.hex_b5.hex_44.Def_Development_EtaleCohomology_WeilConjectures_LocalVanCut
import Definitions.hex_67.hex_56.Def_Development_EtaleCohomology_WeilConjectures_GluePf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp)
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.Gys LateralTheory.EWeil.Gys.LV LateralTheory.EWeil.Gys.LV.GluePf
open LateralTheory.EWeil LateralTheory.EWeil.Gys LateralTheory.EWeil.Gys.LV
namespace LateralTheory.EWeil.Gys.LV.GluePf
theorem _root_.solution (hS : Sig) (hF : ShvSigma) : Glue := by
  intro l _ r P c i n x hx
  choose Q g ht hz using hx
  obtain ⟨P', f, a, hfa, ⟨hX⟩, ⟨hU⟩, hsurj⟩ := hS l r P Q g
  refine ⟨P', f, hsurj fun t => ⟨t, ht t⟩, ?_⟩
  induction x using QuotientAddGroup.induction_on with
  | H z => ?_
  have key : ∀ t, ∃ y : SecI (l ^ c) i (Q t).X (n - 1), resA (l ^ c) i (Q t).j (n - 1) y = 0 ∧
      dA (l ^ c) i (Q t).X (n - 1) n y = resA (l ^ c) i (g t).fX n z.1 := by
    intro t
    have h := hz t
    unfold pullZ at h
    rw [QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h
    obtain ⟨y, hy, e⟩ := h
    exact ⟨y, hy, e⟩
  choose y hy hd using key
  obtain ⟨Y, hY⟩ := (hF _ ((res _ (tw (l ^ c) i)).X (n - 1)) _ hX).2 y
  have hYt : ∀ t, resA (l ^ c) i (a t).fX (n - 1) Y = y t := fun t => congrFun hY t
  unfold pullZ
  rw [QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  refine ⟨Y, ?_, ?_⟩
  · show resA (l ^ c) i P'.j (n - 1) Y = 0
    apply (hF _ ((res _ (tw (l ^ c) i)).X (n - 1)) _ hU).1
    funext t
    change resA (l ^ c) i (a t).fU (n - 1) (resA (l ^ c) i P'.j (n - 1) Y) = resA (l ^ c) i (a t).fU (n - 1) 0
    rw [map_zero, ← resA_comp, (a t).sqU, resA_comp, hYt, hy]
  · show dA (l ^ c) i P'.X (n - 1) n Y = resA (l ^ c) i f.fX n z.1
    apply (hF _ ((res _ (tw (l ^ c) i)).X n) _ hX).1
    funext t
    change resA (l ^ c) i (a t).fX n (dA (l ^ c) i P'.X (n - 1) n Y) = resA (l ^ c) i (a t).fX n (resA (l ^ c) i f.fX n z.1)
    rw [resA_dA, hYt, hd, ← resA_comp, hfa]
end LateralTheory.EWeil.Gys.LV.GluePf
