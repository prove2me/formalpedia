-- Prove2me | solution 1 for NetExtDominance.Introspective.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-10-17T10:53:21.146976+00:00
-- url     : https://prove2.me/submissions/d70d1932-1592-42d7-9693-21a7d86206eb

import Mathlib
import Definitions.hex_e6.hex_6b.Def_NetExtDominance_Introspective_Setting
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Topology
namespace NetworkResearch
open NetExtDominance.Introspective
lemma demand_cont (M : Market) (p : ℝ) : ContinuousOn (M.D p) (Set.Icc (0:ℝ) 1) := by
  exact M.hDcont.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨Set.mem_univ _,hx⟩)
lemma iterate_mem (M : Market) (p x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) (n : ℕ) :
    (M.D p)^[n] x∈Set.Icc (0:ℝ) 1 := by
  induction n with
  | zero => simpa using hx
  | succ n ih => simpa only [Function.iterate_succ_apply',Set.mem_Icc] using M.hD01 p _ ih
lemma iterate_limit (M : Market) (p x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) :
    ∃ q,IsEquilibriumQty M p q ∧ IsIntrospectiveEq M p x q := by
  let u : ℕ → ℝ := fun n => (M.D p)^[n] x
  have hu (n : ℕ) : u n∈Set.Icc (0:ℝ) 1 := iterate_mem M p x hx n
  have hlim : ∃ q,Tendsto u atTop (𝓝 q) := by
    rcases le_total x (M.D p x) with h|h
    · have hm : Monotone u := by
        apply monotone_nat_of_le_succ
        intro n
        induction n with
        | zero => simpa [u] using h
        | succ n ih =>
          simpa only [u,Function.iterate_succ_apply'] using M.hDmono p (hu n) (hu (n+1)) ih
      exact ⟨_,tendsto_atTop_ciSup hm ⟨1,by rintro _ ⟨n,rfl⟩;exact (hu n).2⟩⟩
    · have hm : Antitone u := by
        apply antitone_nat_of_succ_le
        intro n
        induction n with
        | zero => simpa [u] using h
        | succ n ih =>
          simpa only [u,Function.iterate_succ_apply'] using M.hDmono p (hu (n+1)) (hu n) ih
      exact ⟨_,tendsto_atTop_ciInf hm ⟨0,by rintro _ ⟨n,rfl⟩;exact (hu n).1⟩⟩
  obtain ⟨q,hq⟩ := hlim
  have hqmem : q∈Set.Icc (0:ℝ) 1 := isClosed_Icc.mem_of_tendsto hq (Eventually.of_forall hu)
  have hf : Tendsto (fun n => M.D p (u n)) atTop (𝓝 (M.D p q)) :=
    ((demand_cont M p) q hqmem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hq,Eventually.of_forall hu⟩)
  have hs : Tendsto (fun n => u (n+1)) atTop (𝓝 q) := hq.comp (tendsto_add_atTop_nat 1)
  have heq : M.D p q=q := tendsto_nhds_unique hf (by simpa only [u,Function.iterate_succ_apply'] using hs)
  exact ⟨q,⟨hqmem,heq⟩,hq⟩

lemma interior_fixed (M : Market) (p q : ℝ) (hq : q∈Set.Ioo (0:ℝ) 1)
    (hf : M.D p q=q) : M.P q=p := by
  rcases lt_trichotomy (M.P q) p with h|h|h
  · have := M.hPbelow q ⟨hq.1.le,hq.2.le⟩ p h hq.1
    linarith
  · exact h
  · have := M.hPabove q ⟨hq.1.le,hq.2.le⟩ p h hq.2
    linarith

lemma fixed_between (M : Market) (p a b : ℝ) (ha : a∈Set.Icc (0:ℝ) 1)
    (hb : b∈Set.Icc (0:ℝ) 1) (hab : a≤b)
    (hfa : 0≤M.D p a-a) (hfb : M.D p b-b≤0) :
    ∃ q∈Set.Icc a b,M.D p q=q := by
  have hc : ContinuousOn (fun q => M.D p q-q) (Set.Icc a b) :=
    ((demand_cont M p).mono (Set.Icc_subset_Icc ha.1 hb.2)).sub continuousOn_id
  obtain ⟨q,hq,hf⟩ := intermediate_value_Icc' hab hc ⟨hfb,hfa⟩
  exact ⟨q,hq,by linarith⟩
end NetworkResearch
namespace NetworkResearch
open NetExtDominance.Introspective
lemma signs (M : Market) (QL QH : ℝ) (hIO : IsInOut M.P QL QH)
    (p qo qm qi : ℝ) (ho : IsQout M.P QL p qo)
    (hm : IsQmid M.P QL QH p qm) (hi : IsQin M.P QH p qi) :
    M.D p qo=qo ∧ M.D p qm=qm ∧ M.D p qi=qi ∧
      ∀ x∈Set.Icc (0:ℝ) 1,
        (qm<x → x<qi → x<M.D p x) ∧
        (qi<x → M.D p x<x) ∧
        (qo<x → x<qm → M.D p x<x) ∧
        (x<qo → x<M.D p x) := by
  rcases hIO with ⟨hL,hLH,hH,hout,_,hmid,hin,_,_,_⟩
  have hqo : qo∈Set.Icc (0:ℝ) 1 := ⟨ho.1.1,ho.1.2.trans (by linarith)⟩
  have hqm : qm∈Set.Icc (0:ℝ) 1 := ⟨by linarith [hm.1.1],by linarith [hm.1.2]⟩
  have hqi : qi∈Set.Icc (0:ℝ) 1 := ⟨by linarith [hi.1.1],hi.1.2⟩
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [ho.2] using M.hP qo hqo
  · simpa only [hm.2] using M.hP qm hqm
  · simpa only [hi.2] using M.hP qi hqi
  · intro x hx
    refine ⟨?_,?_,?_,?_⟩
    · intro hxm hxi
      apply M.hPabove x hx p _ (lt_of_lt_of_le hxi hqi.2)
      by_cases h : x≤QH
      · have hh := hmid hm.1 ⟨hm.1.1.trans hxm.le,h⟩ hxm
        simpa only [hm.2] using hh
      · have hh := hin ⟨(lt_of_not_ge h).le,hx.2⟩ hi.1 hxi
        simpa only [hi.2] using hh
    · intro hix
      apply M.hPbelow x hx p _ (lt_of_le_of_lt hqi.1 hix)
      have hh := hin hi.1 ⟨hi.1.1.trans hix.le,hx.2⟩ hix
      simpa only [hi.2] using hh
    · intro hox hxm
      apply M.hPbelow x hx p _ (lt_of_le_of_lt hqo.1 hox)
      by_cases h : x≤QL
      · have hh := hout ho.1 ⟨hx.1,h⟩ hox
        simpa only [ho.2] using hh
      · have hh := hmid ⟨(lt_of_not_ge h).le,hxm.le.trans hm.1.2⟩ hm.1 hxm
        simpa only [hm.2] using hh
    · intro hxo
      apply M.hPabove x hx p _ (lt_of_lt_of_le hxo hqo.2)
      have hh := hout ⟨hx.1,hxo.le.trans ho.1.2⟩ ho.1 hxo
      simpa only [ho.2] using hh
end NetworkResearch
namespace NetworkResearch
open NetExtDominance.Introspective
lemma branch_exists (M : Market) (QL QH : ℝ) (hIO : IsInOut M.P QL QH)
    (p : ℝ) (hp1 : pmin M.P QL≤p) (hp2 : p≤pmax M.P QH) :
    ∃ qo qm qi,IsQout M.P QL p qo ∧ IsQmid M.P QL QH p qm ∧ IsQin M.P QH p qi := by
  rcases hIO with ⟨hL,hLH,hH,hout,_,hmid,hin,_,hp0,hpN⟩
  have hLm : QL∈Set.Icc (0:ℝ) 1 := ⟨hL.le,by linarith⟩
  have hHm : QH∈Set.Icc (0:ℝ) 1 := ⟨by linarith,hH.le⟩
  have hDL : M.D p QL≤QL := by
    simpa only [pmin,M.hP QL hLm] using M.hDanti QL hLm hp1
  have hDH : QH≤M.D p QH := by
    simpa only [pmax,M.hP QH hHm] using M.hDanti QH hHm hp2
  have hzero : 0<M.D p 0 := M.hPabove 0 (by norm_num) p (lt_of_le_of_lt hp2 hp0) (by norm_num)
  have hone : M.D p 1<1 := M.hPbelow 1 (by norm_num) p (lt_of_lt_of_le hpN hp1) (by norm_num)
  obtain ⟨qo,hqo,hfo⟩ := fixed_between M p 0 QL (by norm_num) hLm hL.le (by linarith) (by linarith)
  have hqo0 : 0<qo := by
    by_contra h
    have he : qo=0 := by linarith [hqo.1]
    subst qo
    linarith
  have hqoin : qo∈Set.Ioo (0:ℝ) 1 := ⟨hqo0,by linarith [hqo.2]⟩
  obtain ⟨qi,hqi,hfi⟩ := fixed_between M p QH 1 hHm (by norm_num) hH.le (by linarith) (by linarith)
  have hqi1 : qi<1 := by
    by_contra h
    have he : qi=1 := by linarith [hqi.2]
    subst qi
    linarith
  have hqiin : qi∈Set.Ioo (0:ℝ) 1 := ⟨by linarith [hqi.1],hqi1⟩
  have hc : ContinuousOn (fun q => M.D p q-q) (Set.Icc QL QH) :=
    ((demand_cont M p).mono (Set.Icc_subset_Icc hLm.1 hHm.2)).sub continuousOn_id
  obtain ⟨qm,hqm,hfm⟩ := intermediate_value_Icc hLH.le hc (show (0:ℝ)∈Set.Icc (M.D p QL-QL) (M.D p QH-QH) by constructor <;> linarith)
  refine ⟨qo,qm,qi,⟨hqo,interior_fixed M p qo hqoin hfo⟩,?_,⟨hqi,interior_fixed M p qi hqiin hfi⟩⟩
  exact ⟨hqm,interior_fixed M p qm ⟨by linarith [hqm.1],by linarith [hqm.2]⟩ (by linarith)⟩

lemma fixed_antitone_unique (M : Market) (p : ℝ) (S : Set ℝ) (hanti : StrictAntiOn M.P S)
    (x y : ℝ) (hx : IsEquilibriumQty M p x) (hy : IsEquilibriumQty M p y)
    (hxs : x∈S) (hys : y∈S) : x=y := by
  have hnot (a b : ℝ) (ha : IsEquilibriumQty M p a) (hb : IsEquilibriumQty M p b)
      (has : a∈S) (hbs : b∈S) : ¬a<b := by
    intro hab
    have hPa : M.P a≤p := by
      by_contra h
      have := M.hPabove a ha.1 p (lt_of_not_ge h) (lt_of_lt_of_le hab hb.1.2)
      linarith [ha.2]
    have hPb : p≤M.P b := by
      by_contra h
      have := M.hPbelow b hb.1 p (lt_of_not_ge h) (lt_of_le_of_lt ha.1.1 hab)
      linarith [hb.2]
    have := hanti has hbs hab
    linarith
  exact le_antisymm (le_of_not_gt (hnot y x hy hx hys hxs)) (le_of_not_gt (hnot x y hx hy hxs hys))

lemma outside_unique (M : Market) (QL QH : ℝ) (hIO : IsInOut M.P QL QH)
    (p : ℝ) (hp : pmax M.P QH<p ∨ p<pmin M.P QL) :
    ∃! q,IsEquilibriumQty M p q := by
  rcases hIO with ⟨hL,hLH,hH,hout,_,hmid,hin,_,_,_⟩
  obtain ⟨q,hq,_⟩ := iterate_limit M p 0 (by norm_num)
  refine ⟨q,hq,?_⟩
  intro q' hq'
  rcases hp with hp|hp
  · have hbranch (x : ℝ) (hx : IsEquilibriumQty M p x) : x∈Set.Icc 0 QL := by
      refine ⟨hx.1.1,?_⟩
      by_contra h
      have hLx : QL<x := lt_of_not_ge h
      have hPx : M.P x≤M.P QH := by
        by_cases h : x≤QH
        · exact hmid.monotoneOn ⟨hLx.le,h⟩ ⟨hLH.le,le_rfl⟩ h
        · exact hin.antitoneOn ⟨le_rfl,hH.le⟩ ⟨(lt_of_not_ge h).le,hx.1.2⟩ (lt_of_not_ge h).le
      have := M.hPbelow x hx.1 p (lt_of_le_of_lt hPx hp) (hL.trans hLx)
      linarith [hx.2]
    exact fixed_antitone_unique M p _ hout q' q hq' hq (hbranch q' hq') (hbranch q hq)
  · have hbranch (x : ℝ) (hx : IsEquilibriumQty M p x) : x∈Set.Icc QH 1 := by
      refine ⟨?_,hx.1.2⟩
      by_contra h
      have hxH : x<QH := lt_of_not_ge h
      have hPx : M.P QL≤M.P x := by
        by_cases h : x≤QL
        · exact hout.antitoneOn ⟨hx.1.1,h⟩ ⟨hL.le,le_rfl⟩ h
        · exact hmid.monotoneOn ⟨le_rfl,hLH.le⟩ ⟨(lt_of_not_ge h).le,hxH.le⟩ (lt_of_not_ge h).le
      have := M.hPabove x hx.1 p (lt_of_lt_of_le hp hPx) (hxH.trans hH)
      linarith [hx.2]
    exact fixed_antitone_unique M p _ hin q' q hq' hq (hbranch q' hq') (hbranch q hq)

lemma outside_converge (M : Market) (QL QH : ℝ) (hIO : IsInOut M.P QL QH)
    (p : ℝ) (hp : pmax M.P QH<p ∨ p<pmin M.P QL)
    (q : ℝ) (hq : IsEquilibriumQty M p q) (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) :
    IsIntrospectiveEq M p x q := by
  obtain ⟨r,hr,hlim⟩ := iterate_limit M p x hx
  have he := (outside_unique M QL QH hIO p hp).unique hr hq
  simpa only [he] using hlim
end NetworkResearch
namespace NetworkResearch
open NetExtDominance.Introspective
lemma iterate_lower (M : Market) (p x b : ℝ) (hx : x∈Set.Icc (0:ℝ) 1)
    (hb : b∈Set.Icc (0:ℝ) 1) (hbx : b≤x) (hfb : b≤M.D p b) :
    ∀ n,b≤(M.D p)^[n] x := by
  intro n
  induction n with
  | zero => exact hbx
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using hfb.trans (M.hDmono p hb (iterate_mem M p x hx n) ih)
lemma iterate_upper (M : Market) (p x b : ℝ) (hx : x∈Set.Icc (0:ℝ) 1)
    (hb : b∈Set.Icc (0:ℝ) 1) (hxb : x≤b) (hfb : M.D p b≤b) :
    ∀ n,(M.D p)^[n] x≤b := by
  intro n
  induction n with
  | zero => exact hxb
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using (M.hDmono p (iterate_mem M p x hx n) hb ih).trans hfb

lemma sides (M : Market) (QL QH : ℝ) (hIO : IsInOut M.P QL QH)
    (p qo qm qi : ℝ) (ho : IsQout M.P QL p qo)
    (hm : IsQmid M.P QL QH p qm) (hi : IsQin M.P QH p qi)
    (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) :
    (qm<x → IsIntrospectiveEq M p x qi) ∧
    (x<qm → IsIntrospectiveEq M p x qo) ∧
    (x=qm → ∀ k,levelK M p x k=x) := by
  have hL := hIO.1
  have hLH := hIO.2.1
  have hH := hIO.2.2.1
  have hqo : qo∈Set.Icc (0:ℝ) 1 := ⟨ho.1.1,by linarith [ho.1.2]⟩
  have hqm : qm∈Set.Icc (0:ℝ) 1 := ⟨by linarith [hm.1.1],by linarith [hm.1.2]⟩
  have hqi : qi∈Set.Icc (0:ℝ) 1 := ⟨by linarith [hi.1.1],hi.1.2⟩
  obtain ⟨hfo,hfm,hfi,hs⟩ := signs M QL QH hIO p qo qm qi ho hm hi
  refine ⟨?_,?_,?_⟩
  · intro hmx
    obtain ⟨q,hq,hlim⟩ := iterate_limit M p x hx
    have heq : q=qi := by
      by_cases hxi : x≤qi
      · have hfx : x≤M.D p x := by
          rcases lt_or_eq_of_le hxi with hlt|he
          · exact ((hs x hx).1 hmx hlt).le
          · simpa only [he,hfi,le_refl]
        have hqlo : x≤q := ge_of_tendsto hlim (Eventually.of_forall (iterate_lower M p x x hx hx le_rfl hfx))
        have hqhi : q≤qi := le_of_tendsto hlim (Eventually.of_forall (iterate_upper M p x qi hx hqi hxi hfi.le))
        apply le_antisymm hqhi
        by_contra h
        have hh := (hs q hq.1).1 (hmx.trans_le hqlo) (lt_of_not_ge h)
        linarith [hq.2]
      · have hqlo : qi≤q := ge_of_tendsto hlim (Eventually.of_forall (iterate_lower M p x qi hx hqi (lt_of_not_ge hxi).le hfi.ge))
        apply le_antisymm _ hqlo
        by_contra h
        have hh := (hs q hq.1).2.1 (lt_of_not_ge h)
        linarith [hq.2]
    simpa only [heq] using hlim
  · intro hxm
    obtain ⟨q,hq,hlim⟩ := iterate_limit M p x hx
    have heq : q=qo := by
      by_cases hox : qo≤x
      · have hfx : M.D p x≤x := by
          rcases lt_or_eq_of_le hox with hlt|he
          · exact ((hs x hx).2.2.1 hlt hxm).le
          · simpa only [← he,hfo,le_refl]
        have hqlo : qo≤q := ge_of_tendsto hlim (Eventually.of_forall (iterate_lower M p x qo hx hqo hox hfo.ge))
        have hqhi : q≤x := le_of_tendsto hlim (Eventually.of_forall (iterate_upper M p x x hx hx le_rfl hfx))
        apply le_antisymm _ hqlo
        by_contra h
        have hh := (hs q hq.1).2.2.1 (lt_of_not_ge h) (hqhi.trans_lt hxm)
        linarith [hq.2]
      · have hqhi : q≤qo := le_of_tendsto hlim (Eventually.of_forall (iterate_upper M p x qo hx hqo (lt_of_not_ge hox).le hfo.le))
        apply le_antisymm hqhi
        by_contra h
        have hh := (hs q hq.1).2.2.2 (lt_of_not_ge h)
        linarith [hq.2]
    simpa only [heq] using hlim
  · intro he k
    subst x
    induction k with
    | zero => rfl
    | succ k ih => simpa only [levelK,Function.iterate_succ_apply',show (M.D p)^[k] qm=qm from ih,hfm]
end NetworkResearch

open NetExtDominance.Introspective


/-- Proposition 1: the impulse selects one of the three introspective
equilibria between the threshold prices, and the unique equilibrium outside. -/
theorem solution
    (M : Market) (QL QH : ℝ) (hIO : IsInOut M.P QL QH)
    (I0 : ℝ) (hI0 : I0 ∈ Set.Icc (0 : ℝ) 1) (p : ℝ) :
    ((pmin M.P QL ≤ p → p ≤ pmax M.P QH →
      (∃ qo qm qi,
        IsQout M.P QL p qo ∧
        IsQmid M.P QL QH p qm ∧
        IsQin M.P QH p qi) ∧
      ∀ qo qm qi,
        IsQout M.P QL p qo →
        IsQmid M.P QL QH p qm →
        IsQin M.P QH p qi →
        (qm < I0 → IsIntrospectiveEq M p I0 qi) ∧
        (I0 = qm → IsIntrospectiveEq M p I0 qm) ∧
        (I0 < qm → IsIntrospectiveEq M p I0 qo)) ∧
      ((pmax M.P QH < p ∨ p < pmin M.P QL) →
        ∃ q, IsEquilibriumQty M p q ∧
          (∀ q', IsEquilibriumQty M p q' → q' = q) ∧
          IsIntrospectiveEq M p I0 q)) := by
  refine ⟨?_,?_⟩
  · intro hp1 hp2
    refine ⟨NetworkResearch.branch_exists M QL QH hIO p hp1 hp2,?_⟩
    intro qo qm qi ho hm hi
    have hs := NetworkResearch.sides M QL QH hIO p qo qm qi ho hm hi I0 hI0
    refine ⟨hs.1,?_,hs.2.1⟩
    intro he
    have hc : levelK M p I0=(fun _ => qm) := funext (fun k => (hs.2.2 he k).trans he)
    unfold IsIntrospectiveEq
    rw [hc]
    exact tendsto_const_nhds
  · intro hp
    obtain ⟨q,hq,hu⟩ := NetworkResearch.outside_unique M QL QH hIO p hp
    exact ⟨q,hq,hu,NetworkResearch.outside_converge M QL QH hIO p hp q hq I0 hI0⟩



#print axioms solution
