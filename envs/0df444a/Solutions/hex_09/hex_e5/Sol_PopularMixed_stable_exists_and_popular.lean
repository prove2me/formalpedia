-- Prove2me | solution 1 for PopularMixed.stable_exists_and_popular
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T05:33:48.252452+00:00
-- url     : https://prove2.me/submissions/c45d0a5d-397d-427d-91b9-eb6d2ce039a9

import Mathlib
import Definitions.hex_27.hex_b5.Def_PopularMixed_Model

open PopularMixed

private def topEdge {A B : Type*} [Fintype A] [Fintype B] (G : Instance A B) (a : A) (b : B) : Prop :=
  (a,b) ∈ G.E ∧ ∀ j, (a,j) ∈ G.E → G.rankA a b ≤ G.rankA a j

private theorem existsStable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) : ∃ S, G.IsStable S := by
  classical
  suffices aux : ∀ k (H : Instance A B), H.E.card = k → ∃ S, H.IsStable S from aux _ G rfl
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro H hk
    by_cases clash : ∃ a c b, topEdge H a b ∧ topEdge H c b ∧ H.rankB b c < H.rankB b a
    · obtain ⟨a,c,b,ha,hc,hbetter⟩ := clash
      let J : Instance A B := { H with
        E := H.E.erase (a,b)
        rankA_inj := fun u v w hv hw => H.rankA_inj u v w (Finset.mem_of_mem_erase hv) (Finset.mem_of_mem_erase hw)
        rankB_inj := fun u v w hv hw => H.rankB_inj u v w (Finset.mem_of_mem_erase hv) (Finset.mem_of_mem_erase hw) }
      have less : J.E.card < k := hk ▸ Finset.card_lt_card (Finset.erase_ssubset ha.1)
      obtain ⟨S,hm,hstable⟩ := ih _ less J rfl
      have sub : S ⊆ H.E := hm.1.trans (Finset.erase_subset ..)
      refine ⟨S,⟨sub,hm.2⟩,?_⟩
      rintro u v ⟨hu,huA,huB⟩
      by_cases eq : (u,v) = (a,b)
      · cases eq
        apply hstable c b
        refine ⟨Finset.mem_erase.mpr ⟨?_,hc.1⟩,?_,?_⟩
        · intro h; have heq := congrArg Prod.fst h; simp at heq; simpa [heq] using hbetter
        · intro j hj
          have hv := hc.2 j (sub hj)
          apply lt_of_le_of_ne hv
          intro same
          have hjv := H.rankA_inj c b j hc.1 (sub hj) same
          subst j; exact (huB _ hj).asymm hbetter
        · intro i hi; exact hbetter.trans (huB i hi)
      · exact hstable u v ⟨Finset.mem_erase.mpr ⟨eq,hu⟩,huA,huB⟩
    · let S := H.E.filter (fun p => topEdge H p.1 p.2)
      have mem a b : (a,b) ∈ S ↔ topEdge H a b := ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨h.1,h⟩⟩
      refine ⟨S,⟨Finset.filter_subset ..,?_,?_⟩,?_⟩
      · rintro ⟨a,b⟩ hi ⟨_,j⟩ hj rfl
        obtain ⟨hb,hb'⟩ := (mem _ _).mp hi
        obtain ⟨hj,hj'⟩ := (mem _ _).mp hj
        exact Prod.ext rfl (H.rankA_inj _ _ _ hb hj (le_antisymm (hb' _ hj) (hj' _ hb)))
      · rintro ⟨a,b⟩ hi ⟨c,_⟩ hj rfl
        have hu := (mem _ _).mp hi; have hv := (mem _ _).mp hj
        refine Prod.ext ?_ rfl
        apply H.rankB_inj _ _ _ hu.1 hv.1
        exact le_antisymm (le_of_not_gt (fun h => clash ⟨a,c,_,hu,hv,h⟩)) (le_of_not_gt (fun h => clash ⟨c,a,_,hv,hu,h⟩))
      · rintro a b ⟨hab,blocked,_⟩
        let s := Finset.univ.filter (fun j => (a,j) ∈ H.E)
        have hmem j : j ∈ s ↔ (a,j) ∈ H.E := by simp [s]
        obtain ⟨j,hj,hmin⟩ := s.exists_min_image (H.rankA a) ⟨b,(hmem b).mpr hab⟩
        have ht : topEdge H a j := ⟨(hmem _).mp hj,fun j' h => hmin j' ((hmem _).mpr h)⟩
        exact (ht.2 _ hab).not_gt (blocked j ((mem _ _).mpr ht))

theorem solution {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B) :
    (∃ S, G.IsStable S) ∧ ∀ S, G.IsStable S → G.IsPopular S := by
  classical
  refine ⟨existsStable G,?_⟩
  rintro S ⟨hm,hs⟩; refine ⟨hm,?_⟩; intro N hN
  have pairsA (a) (h : G.PrefersA a N S) : ∃ b, (a,b) ∈ N ∧ G.PrefersB b S N := by
    obtain ⟨b,hb,want⟩ := h
    have opp : ¬ ∀ i, (i,b) ∈ S → G.rankB b a < G.rankB b i := fun h => hs a b ⟨hN.1 hb,want,h⟩
    push Not at opp
    obtain ⟨i,hi,hweak⟩ := opp
    have hlt : G.rankB b i < G.rankB b a := lt_of_le_of_ne hweak (by
      intro eq; have hia := G.rankB_inj b i a (hm.1 hi) (hN.1 hb) eq
      exact (lt_irrefl _) (want b (hia ▸ hi)))
    refine ⟨b,hb,i,hi,fun i' hi' => ?_⟩
    have eq : i' = a := congrArg Prod.fst (hN.2.2 _ hi' _ hb rfl); rwa [eq]
  have pairsB (b) (h : G.PrefersB b N S) : ∃ a, (a,b) ∈ N ∧ G.PrefersA a S N := by
    obtain ⟨a,ha,want⟩ := h
    have opp : ¬ ∀ j, (a,j) ∈ S → G.rankA a b < G.rankA a j := fun h => hs a b ⟨hN.1 ha,h,want⟩
    push Not at opp
    obtain ⟨j,hj,hweak⟩ := opp
    have hlt : G.rankA a j < G.rankA a b := lt_of_le_of_ne hweak (by
      intro eq; have hjb := G.rankA_inj a j b (hm.1 hj) (hN.1 ha) eq
      exact (lt_irrefl _) (want a (hjb ▸ hj)))
    refine ⟨a,ha,j,hj,fun j' hj' => ?_⟩
    have eq : j' = b := congrArg Prod.snd (hN.2.1 _ hj' _ ha rfl); rwa [eq]
  let an := Finset.univ.filter (fun a => G.PrefersA a N S)
  let as' := Finset.univ.filter (fun a => G.PrefersA a S N)
  let bn := Finset.univ.filter (fun b => G.PrefersB b N S)
  let bs := Finset.univ.filter (fun b => G.PrefersB b S N)
  choose f hf using fun i : ↥an => pairsA i.1 (Finset.mem_filter.mp i.2).2
  choose g hg using fun i : ↥bn => pairsB i.1 (Finset.mem_filter.mp i.2).2
  let F (i : ↥an) : ↥bs := ⟨f i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hf i).2⟩⟩
  let H (i : ↥bn) : ↥as' := ⟨g i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hg i).2⟩⟩
  have injF : Function.Injective F := fun i j he => Subtype.ext (congrArg Prod.fst (hN.2.2 _ (hf i).1 _ (hf j).1 (congrArg Subtype.val he)))
  have injH : Function.Injective H := fun i j he => Subtype.ext (congrArg Prod.snd (hN.2.1 _ (hg i).1 _ (hg j).1 (congrArg Subtype.val he)))
  have h1 : an.card ≤ bs.card := by simpa using Fintype.card_le_of_injective F injF
  have h2 : bn.card ≤ as'.card := by simpa using Fintype.card_le_of_injective H injH
  change (0:ℤ) ≤ ↑(as'.card + bs.card) - ↑(an.card + bn.card); omega
