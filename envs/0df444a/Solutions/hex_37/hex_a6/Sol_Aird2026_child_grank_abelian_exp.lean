-- Prove2me | solution 1 for Aird2026.child_grank_abelian_exp
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T21:29:22.336428+00:00
-- url     : https://prove2.me/submissions/9144e018-4458-40b7-9ab3-ac65df1f65e6

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
open Matrix
open scoped MatrixGroups
open Aird2026
theorem _root_.solution (G : Type*) [CommGroup G] [Finite G] (n : ℕ) (hn : 1 ≤ n) (h : ∀ x : G, x ^ n = 1) :
    grank G = n.primeFactors.sup (fun q => grank (G ⧸ (powMonoidHom q : G →* G).range)) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  let rhs := n.primeFactors.sup (fun q => grank (G ⧸ (powMonoidHom q : G →* G).range))
  have hgrank_att : ∀ (H : Type _) [Group H] [Fintype H],
      ∃ S : Finset H, S.card = grank H ∧ Subgroup.closure (S : Set H) = ⊤ := by
    intro H _ _
    have hne : {k : ℕ | ∃ S : Finset H, S.card = k ∧ Subgroup.closure (S : Set H) = ⊤}.Nonempty :=
      ⟨(Finset.univ : Finset H).card, Finset.univ, rfl, by simp⟩
    exact Nat.sInf_mem hne
  have hgrank_le : ∀ (H : Type _) [Group H] (S : Finset H),
      Subgroup.closure (S : Set H) = ⊤ → grank H ≤ S.card := by
    intro H _ S hS
    exact Nat.sInf_le ⟨S, rfl, hS⟩
  apply le_antisymm
  · by_cases hn1 : n = 1
    · subst hn1
      have hsub : ∀ x : G, x = 1 := fun x => by simpa using h x
      have hcl : Subgroup.closure ((∅ : Finset G) : Set G) = ⊤ := by
        rw [Subgroup.eq_top_iff']; intro x; rw [hsub x]; exact Subgroup.one_mem _
      have h0 : grank G ≤ 0 := hgrank_le G ∅ hcl
      omega
    · let aq : ℕ → ℕ := fun q => n.factorization q
      let rq : ℕ → ℕ := fun q => n / q ^ aq q
      have hn_pos : 0 < n := by omega
      have hdvd : ∀ q, q ^ aq q ∣ n := fun q => Nat.ordProj_dvd n q
      have hrq_mul : ∀ q, q ^ aq q * rq q = n := fun q => Nat.mul_div_cancel' (hdvd q)
      have haq_pos : ∀ q ∈ n.primeFactors, 0 < aq q := fun q hq =>
        (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn_pos.ne' (Nat.dvd_of_mem_primeFactors hq)
      have hcop : ∀ q ∈ n.primeFactors, Nat.Coprime (q ^ aq q) (rq q) := by
        intro q hq
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        rw [Nat.coprime_pow_left_iff (haq_pos q hq)]
        rw [hqp.coprime_iff_not_dvd]
        exact Nat.not_dvd_ordCompl hqp hn_pos.ne'
      have hp_dvd_rq : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q → p ^ aq p ∣ rq q := by
        intro p hp q hq hpq
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hcop_pq : Nat.Coprime (p ^ aq p) (q ^ aq q) :=
          (hpp.coprime_iff_not_dvd.2 fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hpp hqp).1 hd)).pow _ _
        have hd : p ^ aq p ∣ q ^ aq q * rq q := by rw [hrq_mul q]; exact hdvd p
        exact hcop_pq.dvd_of_dvd_mul_left hd
      -- Helper: if Coprime a b and x ^ b = 1, then (x ^ a) ^ (Nat.gcdA a b) = x
      have hcop_inv : ∀ (a b : ℕ), Nat.Coprime a b → ∀ x : G, x ^ b = 1 →
          (x ^ a) ^ (Nat.gcdA a b) = x := by
        intro a b hab x hxb
        have hbez : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
          have := Nat.gcd_eq_gcd_ab a b; rw [hab.gcd_eq_one, Nat.cast_one] at this; linarith
        have h1 : (x ^ a) ^ (Nat.gcdA a b) = x ^ ((a : ℤ) * Nat.gcdA a b) := by
          rw [← _root_.zpow_natCast x a, ← _root_.zpow_mul]
        have h2 : x ^ ((b : ℤ) * Nat.gcdB a b) = 1 := by
          rw [_root_.zpow_mul, _root_.zpow_natCast, hxb, _root_.one_zpow]
        have h3 : (a : ℤ) * Nat.gcdA a b = 1 - (b : ℤ) * Nat.gcdB a b := by linarith
        rw [h1, h3, _root_.zpow_sub, _root_.zpow_one, h2, inv_one, mul_one]
      have hq_gen : ∀ q ∈ n.primeFactors,
          ∃ f : Fin rhs → G,
            (∀ i, (f i) ^ (q ^ aq q) = 1) ∧
            ∀ y : G, y ^ (q ^ aq q) = 1 → y ∈ Subgroup.closure (Set.range f) := by
        intro q hq
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        let Qq := G ⧸ (powMonoidHom q : G →* G).range
        obtain ⟨Sq, hSq_card, hSq_cl⟩ := hgrank_att Qq
        have hle_rhs : Sq.card ≤ rhs := by
          rw [hSq_card]; exact Finset.le_sup (f := fun p => grank (G ⧸ (powMonoidHom p : G →* G).range)) hq
        have hlift : ∀ z : Qq, ∃ x : G, (x : Qq) = z := fun z => QuotientGroup.mk_surjective z
        choose lift hlift_eq using hlift
        let elts : List G := Sq.toList.map (fun z => (lift z) ^ (rq q))
        have helts_len : elts.length ≤ rhs := by simp [elts, hle_rhs]
        let f : Fin rhs → G := fun i => if h : i.val < elts.length then elts[i.val]'h else 1
        refine ⟨f, fun i => ?_, fun y hy => ?_⟩
        · dsimp only [f]
          split_ifs with hi
          · have hmem : elts[i.val]'hi ∈ elts := List.getElem_mem hi
            rcases List.mem_map.1 hmem with ⟨z, _, hz⟩
            rw [← hz, ← pow_mul, mul_comm (rq q), hrq_mul q]
            exact h (lift z)
          · exact one_pow _
        · let H := Subgroup.closure (Set.range f)
          have hcop1 : Nat.Coprime (rq q) q :=
            Nat.Coprime.coprime_dvd_right (dvd_pow_self q (haq_pos q hq).ne') (hcop q hq).symm
          have hH_surj : ∀ g : G, ∃ h' ∈ H, ∃ w : G, g = h' * w ^ q := by
            let π := QuotientGroup.mk' (powMonoidHom q : G →* G).range
            have hSq_sub : (Sq : Set Qq) ⊆ (Subgroup.map π H : Set Qq) := by
              intro z hz
              have hmem_l : (lift z) ^ (rq q) ∈ elts :=
                List.mem_map.2 ⟨z, Finset.mem_toList.2 hz, rfl⟩
              obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_l
              have hfin_mem : (lift z) ^ (rq q) ∈ H := by
                apply Subgroup.subset_closure
                refine ⟨⟨idx, lt_of_lt_of_le hidx_lt helts_len⟩, ?_⟩
                simp [f, hidx_lt, hidx_eq]
              let u : ℤ := Nat.gcdA (rq q) q
              let v : ℤ := Nat.gcdB (rq q) q
              have hbez : (rq q : ℤ) * u + (q : ℤ) * v = 1 := by
                have := Nat.gcd_eq_gcd_ab (rq q) q; rw [hcop1.gcd_eq_one, Nat.cast_one] at this; linarith
              refine ⟨((lift z) ^ (rq q)) ^ u, Subgroup.zpow_mem H hfin_mem u, ?_⟩
              simp only [π, QuotientGroup.mk'_apply]
              have hpow : ((lift z) ^ (rq q)) ^ u = lift z * ((lift z) ^ (-v)) ^ q := by
                rw [← _root_.zpow_natCast (lift z) (rq q), ← _root_.zpow_mul, ← _root_.zpow_natCast ((lift z) ^ (-v)) q,
                    ← _root_.zpow_mul]
                have hexp : (rq q : ℤ) * u = 1 + -v * (q : ℤ) := by linarith
                rw [hexp, _root_.zpow_add, _root_.zpow_one]
              rw [hpow, QuotientGroup.mk_mul]
              have h1 : ((((lift z) ^ (-v)) ^ q : G) : Qq) = 1 := by
                rw [QuotientGroup.eq_one_iff]
                exact ⟨(lift z) ^ (-v), rfl⟩
              rw [h1, mul_one, hlift_eq z]
            have hmap_top : Subgroup.map π H = ⊤ := by
              rw [eq_top_iff, ← hSq_cl, Subgroup.closure_le]
              exact hSq_sub
            intro g
            have hmem : π g ∈ Subgroup.map π H := by rw [hmap_top]; trivial
            rcases hmem with ⟨h', hh', heq⟩
            simp only [π, QuotientGroup.mk'_apply] at heq
            have h2 : ((h'⁻¹ * g : G) : Qq) = 1 := by
              rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, heq, inv_mul_cancel]
            rw [QuotientGroup.eq_one_iff] at h2
            rcases h2 with ⟨w, hw⟩
            simp only [powMonoidHom_apply] at hw
            exact ⟨h', hh', w, by rw [hw]; group⟩
          have hstep : ∀ y : G, y ^ (q ^ aq q) = 1 →
              ∃ h' ∈ H, ∃ w : G, w ^ (q ^ aq q) = 1 ∧ y = h' * w ^ q := by
            intro y hy
            obtain ⟨h', hh', w, hw⟩ := hH_surj y
            let u : ℤ := Nat.gcdA (rq q) (q ^ aq q)
            let w' : G := (w ^ (rq q)) ^ u
            have hw'_ord : w' ^ (q ^ aq q) = 1 := by
              dsimp only [w']
              rw [← _root_.zpow_natCast _ (q ^ aq q), ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, _root_.zpow_natCast,
                  ← pow_mul, mul_comm (rq q), hrq_mul q, h w, _root_.one_zpow]
            have hwq_ord : (w ^ q) ^ (q ^ aq q) = 1 := by
              have h'ord : h' ^ (q ^ aq q) = 1 := by
                have hsub : H ≤ (powMonoidHom (q ^ aq q) : G →* G).ker := by
                  rw [Subgroup.closure_le]
                  rintro _ ⟨i, rfl⟩
                  simp only [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply]
                  dsimp only [f]
                  split_ifs with hi
                  · have hmem : elts[i.val]'hi ∈ elts := List.getElem_mem hi
                    rcases List.mem_map.1 hmem with ⟨z, _, hz⟩
                    rw [← hz, ← pow_mul, mul_comm (rq q), hrq_mul q]; exact h (lift z)
                  · exact one_pow _
                exact hsub hh'
              have hwq_eq : w ^ q = h'⁻¹ * y := by rw [hw]; group
              rw [hwq_eq, mul_pow, inv_pow, h'ord, inv_one, one_mul, hy]
            have hw'_pow : w' ^ q = w ^ q := by
              dsimp only [w']
              rw [← _root_.zpow_natCast _ q, ← _root_.zpow_mul, mul_comm u (q : ℤ), _root_.zpow_mul, _root_.zpow_natCast,
                  ← pow_mul, mul_comm (rq q) q, pow_mul]
              exact hcop_inv (rq q) (q ^ aq q) (hcop q hq).symm (w ^ q) hwq_ord
            exact ⟨h', hh', w', hw'_ord, by rw [hw'_pow]; exact hw⟩
          have hind : ∀ j : ℕ, ∀ y : G, y ^ (q ^ aq q) = 1 →
              ∃ h' ∈ H, ∃ w : G, w ^ (q ^ aq q) = 1 ∧ y = h' * w ^ (q ^ j) := by
            intro j
            induction j with
            | zero => intro y hy; exact ⟨1, Subgroup.one_mem H, y, hy, by simp⟩
            | succ j ih =>
              intro y hy
              obtain ⟨h₁, hh₁, w₁, hw₁, hy₁⟩ := ih y hy
              obtain ⟨h₂, hh₂, w₂, hw₂, hw₁₂⟩ := hstep w₁ hw₁
              refine ⟨h₁ * h₂ ^ (q ^ j), Subgroup.mul_mem H hh₁ (Subgroup.pow_mem H hh₂ _),
                w₂, hw₂, ?_⟩
              rw [hy₁, hw₁₂, mul_pow, ← pow_mul, pow_succ', mul_assoc]
          obtain ⟨h', hh', w, hw, hyw⟩ := hind (aq q) y hy
          rw [hyw, hw, mul_one]; exact hh'
      choose fq hfq_ord hfq_gen using hq_gen
      let g : Fin rhs → G := fun i => ∏ q ∈ n.primeFactors.attach, fq q.1 q.2 i
      let T : Finset G := Finset.univ.image g
      have hT_card : T.card ≤ rhs := by
        calc T.card ≤ (Finset.univ : Finset (Fin rhs)).card := Finset.card_image_le
          _ = rhs := by simp
      have hT_top : Subgroup.closure (T : Set G) = ⊤ := by
        have hfq_mem : ∀ (q : ℕ) (hq : q ∈ n.primeFactors) (i : Fin rhs),
            fq q hq i ∈ Subgroup.closure (T : Set G) := by
          intro q hq i
          let u : ℤ := Nat.gcdA (rq q) (q ^ aq q)
          have hg_mem : g i ∈ Subgroup.closure (T : Set G) :=
            Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩))
          have hpow_eq : ((g i) ^ (rq q)) ^ u = fq q hq i := by
            dsimp only [g]
            rw [← Finset.prod_pow, Finset.prod_eq_single ⟨q, hq⟩]
            · exact hcop_inv (rq q) (q ^ aq q) (hcop q hq).symm (fq q hq i) (hfq_ord q hq i)
            · intro p _ hpne
              have hpneq : p.1 ≠ q := fun heq => hpne (Subtype.ext heq)
              rcases hp_dvd_rq p.1 p.2 q hq hpneq with ⟨k, hk⟩
              rw [hk, pow_mul, hfq_ord p.1 p.2 i, one_pow]
            · intro h; exact absurd (Finset.mem_attach _ _) h
          rw [← hpow_eq]
          exact Subgroup.zpow_mem _ (Subgroup.pow_mem _ hg_mem _) _
        have hGq_sub : ∀ (q : ℕ) (hq : q ∈ n.primeFactors) (y : G),
            y ^ (q ^ aq q) = 1 → y ∈ Subgroup.closure (T : Set G) := by
          intro q hq y hy
          have h1 := hfq_gen q hq y hy
          have hle : Subgroup.closure (Set.range (fq q hq)) ≤ Subgroup.closure (T : Set G) := by
            rw [Subgroup.closure_le]
            rintro _ ⟨i, rfl⟩; exact hfq_mem q hq i
          exact hle h1
        have hbezout : ∃ c : ℕ → ℤ, ∑ q ∈ n.primeFactors, c q * (rq q : ℤ) = 1 := by
          have hgcd : n.primeFactors.gcd rq = 1 := by
            by_contra hne
            obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
            have hne_pf : n.primeFactors.Nonempty := by
              rcases Nat.exists_prime_and_dvd hn1 with ⟨q, hq, hqd⟩
              exact ⟨q, Nat.mem_primeFactors.2 ⟨hq, hqd, hn_pos.ne'⟩⟩
            rcases hne_pf with ⟨q₀, hq₀⟩
            have hp_dvd_n : p ∣ n := by
              have h1 : p ∣ rq q₀ := dvd_trans hpd (Finset.gcd_dvd hq₀)
              rw [← hrq_mul q₀]; exact dvd_mul_of_dvd_right h1 _
            have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hp_dvd_n, hn_pos.ne'⟩
            have hp_dvd_rp : p ∣ rq p := dvd_trans hpd (Finset.gcd_dvd hp_mem)
            exact Nat.not_dvd_ordCompl hp hn_pos.ne' hp_dvd_rp
          have hlin : ∀ s : Finset ℕ, ∃ c : ℕ → ℤ, ∑ q ∈ s, c q * (rq q : ℤ) = ((s.gcd rq : ℕ) : ℤ) := by
            intro s
            induction s using Finset.induction_on with
            | empty => exact ⟨fun _ => 0, by simp⟩
            | insert a s ha ih =>
              rcases ih with ⟨c, hc⟩
              let u := Nat.gcdA (rq a) (s.gcd rq)
              let v := Nat.gcdB (rq a) (s.gcd rq)
              refine ⟨fun q => if q = a then u else v * c q, ?_⟩
              rw [Finset.sum_insert ha]; dsimp only; rw [if_pos rfl]
              have hrest : ∑ q ∈ s, (if q = a then u else v * c q) * (rq q : ℤ) =
                  v * ∑ q ∈ s, c q * (rq q : ℤ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun q hq => ?_
                have hne : q ≠ a := fun heq => ha (heq ▸ hq)
                rw [if_neg hne]; ring
              rw [hrest, hc, Finset.gcd_insert]
              have hbez : ((GCDMonoid.gcd (rq a) (s.gcd rq) : ℕ) : ℤ) = (rq a : ℤ) * u + ((s.gcd rq : ℕ) : ℤ) * v :=
                Nat.gcd_eq_gcd_ab (rq a) (s.gcd rq)
              linarith
          rcases hlin n.primeFactors with ⟨c, hc⟩
          rw [hgcd, Nat.cast_one] at hc
          exact ⟨c, hc⟩
        rcases hbezout with ⟨c, hc⟩
        rw [Subgroup.eq_top_iff']
        intro x
        have hx_eq : x = ∏ q ∈ n.primeFactors, (x ^ (rq q)) ^ (c q) := by
          have h1 : ∏ q ∈ n.primeFactors, (x ^ (rq q)) ^ (c q) = x ^ (∑ q ∈ n.primeFactors, c q * (rq q : ℤ)) := by
            have hgen : ∀ s : Finset ℕ, ∏ q ∈ s, (x ^ (rq q)) ^ (c q) = x ^ (∑ q ∈ s, c q * (rq q : ℤ)) := by
              intro s; induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, _root_.zpow_add,
                    ← _root_.zpow_natCast x (rq a), ← _root_.zpow_mul, mul_comm (c a)]
            exact hgen n.primeFactors
          rw [h1, hc, _root_.zpow_one]
        rw [hx_eq]
        refine Subgroup.prod_mem _ fun q hq => Subgroup.zpow_mem _ ?_ (c q)
        refine hGq_sub q hq (x ^ (rq q)) ?_
        rw [← pow_mul, mul_comm (rq q), hrq_mul q]
        exact h x
      exact le_trans (hgrank_le G T hT_top) hT_card
  · refine Finset.sup_le fun q hq => ?_
    obtain ⟨S, hS_card, hS_cl⟩ := hgrank_att G
    let π := QuotientGroup.mk' (powMonoidHom q : G →* G).range
    have hcl : Subgroup.closure ((S.image π : Finset (G ⧸ (powMonoidHom q : G →* G).range)) : Set (G ⧸ (powMonoidHom q : G →* G).range)) = ⊤ := by
      rw [Finset.coe_image]
      have hmap : Subgroup.closure (π '' (S : Set G)) = Subgroup.map π (Subgroup.closure (S : Set G)) := by
        rw [MonoidHom.map_closure]
      rw [hmap, hS_cl, Subgroup.eq_top_iff']
      intro y; obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ y
      exact ⟨x, Subgroup.mem_top x, rfl⟩
    calc grank (G ⧸ (powMonoidHom q : G →* G).range)
        ≤ (S.image π).card := hgrank_le _ (S.image π) hcl
      _ ≤ S.card := Finset.card_image_le
      _ = grank G := hS_card
