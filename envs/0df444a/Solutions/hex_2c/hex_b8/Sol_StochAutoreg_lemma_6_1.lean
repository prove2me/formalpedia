-- Prove2me | solution 1 for StochAutoreg.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:28:33.147147+00:00
-- url     : https://prove2.me/submissions/d77e93c7-9c95-4950-a10a-265ec75f1e82

import Mathlib
import Definitions.hex_dc.hex_21.Def_StochAutoreg_IsPlacement
import Definitions.hex_cf.hex_a1.Def_StochAutoreg_root
import Definitions.hex_27.hex_a5.Def_StochAutoreg_isolate
import Definitions.hex_24.hex_21.Def_StochAutoreg_qE2E
import Definitions.hex_ab.hex_77.Def_StochAutoreg_trajPMF

open StochAutoreg

theorem L61_lastToken_cons (m : ℕ) (b : Bool) (z : Fin (m + 1) → Bool) :
    lastToken (Fin.cons b z : Fin (m + 2) → Bool) = lastToken z := by
  simp only [lastToken, Nat.zero_lt_succ, dite_true]
  rfl

theorem L61_qE2E_split (g : Generator) (M : ℕ) (x : List Bool) :
    qE2E g (M + 1) x = ∑ b : Bool, ∑ z : Fin M → Bool,
      if lastToken (Fin.cons b z : Fin (M + 1) → Bool) = true then
        bernMass (g x) b * trajMass g M (x ++ [b]) z else 0 := by
  unfold qE2E
  rw [← (Fin.consEquiv (fun _ : Fin (M + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, trajMass_cons]

theorem L61_qE2E_one (g : Generator) (x : List Bool) : qE2E g 1 x = g x := by
  rw [L61_qE2E_split]
  simp [lastToken, trajMass, bernMass]

theorem L61_qE2E_succ (g : Generator) (m : ℕ) (x : List Bool) :
    qE2E g (m + 2) x = ∑ b : Bool, bernMass (g x) b * qE2E g (m + 1) (x ++ [b]) := by
  rw [L61_qE2E_split]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold qE2E
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [L61_lastToken_cons]
  split_ifs <;> simp

/-- constant final law -/
theorem L61_const (g : Generator) (c : ℝ) (m : ℕ) : ∀ x : List Bool,
    (∀ y : List Bool, y.length = x.length + m → (g y : ℝ) = c) → qE2E g (m + 1) x = c := by
  induction m with
  | zero => intro x h; rw [L61_qE2E_one]; exact h x (by simp)
  | succ m ih =>
    intro x h
    rw [L61_qE2E_succ]
    have : ∀ b : Bool, qE2E g (m + 1) (x ++ [b]) = c := fun b =>
      ih _ fun y hy => h y (by simp at hy; omega)
    simp [this, bernMass]
    ring

/-- agreement on all extensions -/
theorem L61_ext (g g' : Generator) (m : ℕ) : ∀ x : List Bool,
    (∀ y : List Bool, x <+: y → g y = g' y) → qE2E g (m + 1) x = qE2E g' (m + 1) x := by
  induction m with
  | zero => intro x h; rw [L61_qE2E_one, L61_qE2E_one, h x (List.prefix_refl x)]
  | succ m ih =>
    intro x h
    rw [L61_qE2E_succ, L61_qE2E_succ, h x (List.prefix_refl x)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ih _ fun y hy => h y ((List.prefix_append x [b]).trans hy)]

theorem L61_isolate_eq {ι : Type} (M : ℕ) (b : ι → List Bool) (π π' : ι → List Bool → unitInterval)
    (y : List Bool) (h : ¬ ∃ p : ι × List Bool, y = root b p.1 ++ p.2 ∧ p.2.length < M) :
    isolate M b π y = isolate M b π' y := by
  unfold isolate
  simp only [dif_neg h]

theorem solution (M K : ℕ) (hM : 2 ≤ M) (hK : 1 ≤ K) :
    (∃ b : Fin K → List Bool, IsPlacement b) ∧
    ∀ {ι : Type} (b : ι → List Bool), IsPlacement b →
      Function.Injective (root b) ∧
      (∀ (π : ι → List Bool → unitInterval) (j : ι) (z : List Bool), z.length < M →
        isolate M b π (root b j ++ z) = π j z) ∧
      ∀ (π π' : ι → List Bool → unitInterval) (x : List Bool), x ∉ Set.range (root b) →
        qE2E (isolate M b π) M x = qE2E (isolate M b π') M x := by
  refine ⟨⟨fun i => List.ofFn (fun k : Fin K => decide (k = i)), ?_, ?_⟩, ?_⟩
  · intro i j h
    have h2 := congrFun (List.ofFn_injective h) i
    simpa using h2
  · intro i j; simp
  intro ι b hb
  obtain ⟨hinj, hlen⟩ := hb
  have hrootinj : Function.Injective (root b) := by
    intro i j h
    unfold root at h
    exact hinj (List.append_inj_left' h rfl)
  have huniq : ∀ (i j : ι) (z z' : List Bool), root b i ++ z = root b j ++ z' → i = j ∧ z = z' := by
    intro i j z z' h
    have hl : (root b i).length = (root b j).length := by simp [root, hlen i j]
    have := List.append_inj h hl
    exact ⟨hrootinj this.1, this.2⟩
  refine ⟨hrootinj, ?_, ?_⟩
  · intro π j z hz
    have hex : ∃ p : ι × List Bool, root b j ++ z = root b p.1 ++ p.2 ∧ p.2.length < M :=
      ⟨(j, z), rfl, hz⟩
    unfold isolate
    simp only [dif_pos hex]
    obtain ⟨h1, h2⟩ := huniq _ _ _ _ hex.choose_spec.1
    rw [← h1, ← h2]
  · intro π π' x hx
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨j0⟩⟩
    · rw [Subsingleton.elim π π']
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    set L := (b j0).length with hL
    have hbl : ∀ j, (b j).length = L := fun j => hlen j j0
    have hrl : ∀ j, (root b j).length = L + 1 := fun j => by simp [root, hbl]
    -- states not of root form
    have hshort : ∀ y : List Bool, y.length ≤ L →
        ¬ ∃ p : ι × List Bool, y = root b p.1 ++ p.2 ∧ p.2.length < m + 1 := by
      rintro y hy ⟨p, rfl, -⟩
      simp [hrl] at hy
      omega
    -- extension lemma for length L+1 non-roots
    have hN : ∀ x : List Bool, x.length = L + 1 → x ∉ Set.range (root b) → ∀ k,
        qE2E (isolate (m + 1) b π) (k + 1) x = qE2E (isolate (m + 1) b π') (k + 1) x := by
      intro x hxl hxr k
      apply L61_ext
      intro y hxy
      apply L61_isolate_eq
      rintro ⟨p, rfl, -⟩
      have hp : root b p.1 <+: root b p.1 ++ p.2 := List.prefix_append _ _
      have := List.prefix_of_prefix_length_le hxy hp (by rw [hxl, hrl])
      exact hxr ⟨p.1, (this.eq_of_length (by rw [hxl, hrl])).symm⟩
    have hC : ∀ k : ℕ, ∀ x : List Bool, x.length ≤ L →
        qE2E (isolate (m + 1) b π) (k + 1) x = qE2E (isolate (m + 1) b π') (k + 1) x := by
      intro k
      induction k with
      | zero =>
        intro x hxl
        rw [L61_qE2E_one, L61_qE2E_one, L61_isolate_eq _ _ _ _ _ (hshort x hxl)]
      | succ k ih =>
        intro x hxl
        rw [L61_qE2E_succ, L61_qE2E_succ, L61_isolate_eq _ _ π π' _ (hshort x hxl)]
        rcases Nat.lt_or_ge x.length L with hlt | hge
        · refine Finset.sum_congr rfl fun c _ => ?_
          rw [ih _ (by simp; omega)]
        · have hxL : x.length = L := le_antisymm hxl hge
          by_cases hxb : ∃ j, x = b j
          · have h0 : isolate (m + 1) b π' x = 0 := by
              unfold isolate
              simp only [dif_neg (hshort x hxl), if_pos hxb]
            have hf : x ++ [false] ∉ Set.range (root b) := by
              rintro ⟨j, hj⟩
              unfold root at hj
              have := (List.append_inj' hj rfl).2
              simp at this
            simp only [Fintype.sum_bool, h0, bernMass]
            simp [hN _ (by simp [hxL]) hf k]
          · refine Finset.sum_congr rfl fun c _ => ?_
            refine congrArg _ (hN (x ++ [c]) (by rw [List.length_append, hxL]; rfl) ?_ k)
            rintro ⟨j, hj⟩
            unfold root at hj
            exact hxb ⟨j, ((List.append_inj' hj rfl).1).symm⟩
    rcases Nat.lt_or_ge x.length (L + 1) with h1 | h1
    · exact hC m x (by omega)
    rcases Nat.eq_or_lt_of_le h1 with h2 | h2
    · exact hN x h2.symm hx m
    · have hval : ∀ ρ : ι → List Bool → unitInterval,
          qE2E (isolate (m + 1) b ρ) (m + 1) x = (clampI (1 / 2) : ℝ) := by
        intro ρ
        apply L61_const
        intro y hy
        have h1 : ¬ ∃ p : ι × List Bool, y = root b p.1 ++ p.2 ∧ p.2.length < m + 1 := by
          rintro ⟨p, rfl, hp⟩
          rw [List.length_append, hrl] at hy
          omega
        have h2' : ¬ ∃ j, y = b j := by
          rintro ⟨j, rfl⟩
          rw [hbl] at hy; omega
        unfold isolate
        simp only [dif_neg h1, if_neg h2']
      rw [hval, hval]
