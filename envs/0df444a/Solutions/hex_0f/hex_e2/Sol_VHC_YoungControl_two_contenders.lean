-- Prove2me | solution 1 for VHC.YoungControl.two_contenders
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T17:18:44.706315+00:00
-- url     : https://prove2.me/submissions/02323ee7-94eb-404f-a170-30899ef05452

import Theorems.hex_6c.hex_8e.Thm_VHC_youngWinner_iff_certificate

open VHC

private theorem two_voters {C : Finset ℕ} {V : List (List ℕ)}
    (hc : C.Nonempty) (hr : CompleteVotes C V) (hv : 2 ≤ V.length) :
    ∃ d W, W.Sublist V ∧ WeakCondorcet C W d ∧ W.length = 2 := by
  rcases V with _ | ⟨u,V⟩
  · simp at hv
  rcases V with _ | ⟨v,V⟩
  · simp at hv
  have hu := (hr u (List.mem_cons_self ..)).2
  rcases u with _ | ⟨d,u⟩
  · obtain ⟨c,hc⟩ := hc
    rw [← hu] at hc
    simp at hc
  have hd : d ∈ C := hu ▸ List.mem_toFinset.mpr (List.mem_cons_self ..)
  refine ⟨d,[d::u,v], ((List.nil_sublist V).cons_cons v).cons_cons (d::u),
    ⟨hd,?_⟩,rfl⟩
  intro e he hne
  have hem : e ∈ d::u := List.mem_toFinset.mp (hu.symm ▸ he)
  have hbetter : Prefers (d::u) d e := by
    refine ⟨List.mem_cons_self ..,hem,?_⟩
    simp [List.idxOf_cons, hne, Ne.symm hne]
  have hn : ¬ Prefers (d::u) e d := fun h => (Nat.not_lt_of_ge hbetter.2.2.le) h.2.2
  by_cases hp : Prefers v d e <;> by_cases hq : Prefers v e d <;>
    simp [margin,List.filter_cons,hbetter,hn,hp,hq]

theorem solution {C : Finset ℕ} {V : List (List ℕ)} {p q sp sq : ℕ}
    (hr : CompleteVotes C V) (hv : 2 ≤ V.length)
    (hsp : IsYoungScore C V p sp) (hsq : IsYoungScore C V q sq)
    (hcap : ∀ d ∈ C, d ≠ p → d ≠ q → ∀ W, W.Sublist V →
      WeakCondorcet C W d → W.length ≤ 2) :
    YoungWinner C V p ↔ 2 ≤ sp ∧ sq ≤ sp := by
  obtain ⟨Wp,hWp,hlenp,hp⟩ := hsp.1
  obtain ⟨Wq,hWq,hlenq,hq⟩ := hsq.1
  constructor
  · intro win
    obtain ⟨W,hW,hw,hm⟩ := (youngWinner_iff_certificate C V p).mp win
    have hle := hsp.2 W hW hw
    obtain ⟨d,U,hU,hd,hlen⟩ := two_voters ⟨p,hp.1⟩ hr hv
    exact ⟨hlen ▸ (hm d U hU hd).trans hle, hlenq ▸ (hm q Wq hWq hq).trans hle⟩
  · rintro ⟨h2,hqp⟩
    apply (youngWinner_iff_certificate C V p).mpr
    refine ⟨Wp,hWp,hp,?_⟩
    intro d W hW hd
    rw [hlenp]
    by_cases dp : d=p
    · exact hsp.2 W hW (dp ▸ hd)
    by_cases dq : d=q
    · exact (hsq.2 W hW (dq ▸ hd)).trans hqp
    · exact (hcap d hd.1 dp dq W hW hd).trans h2
