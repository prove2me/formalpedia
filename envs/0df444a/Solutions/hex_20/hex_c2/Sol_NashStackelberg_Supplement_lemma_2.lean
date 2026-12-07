-- Prove2me | solution 1 for NashStackelberg.Supplement.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:37:50.164049+00:00
-- url     : https://prove2.me/submissions/f35a28a4-50b1-4b0e-8b0c-999581d0de8b

import Mathlib
import Definitions.hex_42.hex_94.Def_NashStackelberg_Supplement_HasStackelbergExtForm

open NashStackelberg
open NashStackelberg.Supplement

/-- **Lemma 2: Stackelberg feasible regions are closed under Cartesian products** (Carvalho,
Dragotto, Feijoo, Lodi & Sankaranarayanan, *When Nash Meets Stackelberg*, arXiv:1910.06452v6,
EC §9.1, Lemma 2, p.30, proof p.31).

If `S ⊆ ℝ^{n₁}` and `T ⊆ ℝ^{n₂}` have extended formulations as Stackelberg feasible regions,
then so does `S × T ⊆ ℝ^{n₁ + n₂}`.

**Formalization Note.** `S × T` is the set of `x : Fin (n₁ + n₂) → ℝ` whose first `n₁`
coordinates lie in `S` and whose last `n₂` coordinates lie in `T`. -/
theorem solution {n₁ n₂ : ℕ} (S : Set (Fin n₁ → ℝ)) (T : Set (Fin n₂ → ℝ))
    (hS : HasStackelbergExtForm S) (hT : HasStackelbergExtForm T) :
    HasStackelbergExtForm
      {x : Fin (n₁ + n₂) → ℝ |
        (fun i => x (Fin.castAdd n₂ i)) ∈ S ∧ (fun j => x (Fin.natAdd n₁ j)) ∈ T} := by
          open Matrix in
          have hmat : ∀ {a b c d N : ℕ} (M₁ : Matrix (Fin a) (Fin c) ℝ) (M₂ : Matrix (Fin b) (Fin d) ℝ)
              (f₁ : Fin c → Fin N) (f₂ : Fin d → Fin N), ∃ M : Matrix (Fin (a+b)) (Fin N) ℝ,
              ∀ w, M *ᵥ w = Fin.append (M₁ *ᵥ fun i => w (f₁ i)) (M₂ *ᵥ fun i => w (f₂ i)) := by
            intro a b c d N M₁ M₂ f₁ f₂
            let L : (Fin N → ℝ) →ₗ[ℝ] (Fin (a+b) → ℝ) :=
              { toFun := fun w => Fin.append (M₁ *ᵥ fun i => w (f₁ i)) (M₂ *ᵥ fun i => w (f₂ i))
                map_add' := by
                  intro v w
                  funext i
                  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
                  · simp only [Fin.append_left, Pi.add_apply]
                    rw [← Pi.add_apply (M₁ *ᵥ _), ← Matrix.mulVec_add]; rfl
                  · simp only [Fin.append_right, Pi.add_apply]
                    rw [← Pi.add_apply (M₂ *ᵥ _), ← Matrix.mulVec_add]; rfl
                map_smul' := by
                  intro r v
                  funext i
                  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
                  · simp only [Fin.append_left, Pi.smul_apply, RingHom.id_apply]
                    rw [← Pi.smul_apply r (M₁ *ᵥ _), ← Matrix.mulVec_smul]; rfl
                  · simp only [Fin.append_right, Pi.smul_apply, RingHom.id_apply]
                    rw [← Pi.smul_apply r (M₂ *ᵥ _), ← Matrix.mulVec_smul]; rfl }
            exact ⟨LinearMap.toMatrix' L, fun w => by rw [LinearMap.toMatrix'_mulVec]; rfl⟩
          have hdot : ∀ {a b : ℕ} (v w : Fin (a+b) → ℝ), v ⬝ᵥ w =
              (fun i => v (Fin.castAdd b i)) ⬝ᵥ (fun i => w (Fin.castAdd b i)) +
              (fun i => v (Fin.natAdd a i)) ⬝ᵥ (fun i => w (Fin.natAdd a i)) := by
            intro a b v w
            simp only [dotProduct, Fin.sum_univ_add]
          have hle : ∀ {a b : ℕ} (v w : Fin a → ℝ) (v' w' : Fin b → ℝ),
              Fin.append v v' ≤ Fin.append w w' ↔ v ≤ w ∧ v' ≤ w' := by
            intro a b v w v' w'
            simp only [Pi.le_def, Fin.forall_fin_add, Fin.append_left, Fin.append_right]
          have hadd : ∀ {a b : ℕ} (v w : Fin a → ℝ) (v' w' : Fin b → ℝ),
              Fin.append v v' + Fin.append w w' = Fin.append (v + w) (v' + w') := by
            intro a b v w v' w'
            funext i
            refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
          have hsol : ∀ {m D R : ℕ} (c : Fin 1 → Fin D → ℝ) (C : Fin 1 → Fin 1 → Matrix (Fin D) (Fin D) ℝ)
              (H : Fin 1 → Matrix (Fin D) (Fin m) ℝ) (A : Fin 1 → Matrix (Fin R) (Fin m) ℝ)
              (B : Fin 1 → Matrix (Fin R) (Fin D) ℝ) (b : Fin 1 → Fin R → ℝ)
              (hpsd : ∀ (k : Fin 1) (v : Fin D → ℝ), 0 ≤ v ⬝ᵥ ((0 : Fin 1 → Matrix (Fin D) (Fin D) ℝ) k *ᵥ v))
              (w : Fin m → ℝ) (y : Fin 1 → Fin D → ℝ),
              y ∈ (NashStackelberg.FollowerGame.mk 1 (fun _ => D) 0 hpsd c C H (fun _ => R) A B b).SOL w ↔
              (A 0 *ᵥ w + B 0 *ᵥ y 0 ≤ b 0 ∧ ∀ v, A 0 *ᵥ w + B 0 *ᵥ v ≤ b 0 →
                c 0 ⬝ᵥ y 0 + (H 0 *ᵥ w) ⬝ᵥ y 0 ≤ c 0 ⬝ᵥ v + (H 0 *ᵥ w) ⬝ᵥ v) := by
            intro m D R c C H A B b hpsd w y
            simp [NashStackelberg.FollowerGame.SOL, NashStackelberg.IsPNE, Fin.forall_fin_one]
          obtain ⟨p₁, ⟨K₁, d₁, Q₁, Qpsd₁, c₁, C₁, H₁, r₁, A₁, B₁, b₁⟩, hK₁, hQ₁, rL₁, AL₁, BL₁, bL₁, hS⟩ := hS
          obtain ⟨p₂, ⟨K₂, d₂, Q₂, Qpsd₂, c₂, C₂, H₂, r₂, A₂, B₂, b₂⟩, hK₂, hQ₂, rL₂, AL₂, BL₂, bL₂, hT⟩ := hT
          dsimp only at hK₁ hK₂ hQ₁ hQ₂
          subst hK₁ hK₂
          obtain rfl : Q₁ = 0 := funext hQ₁
          obtain rfl : Q₂ = 0 := funext hQ₂
          obtain ⟨D₁, rfl⟩ : ∃ D, d₁ = fun _ => D := ⟨d₁ 0, funext fun k => by rw [Subsingleton.elim k 0]⟩
          obtain ⟨D₂, rfl⟩ : ∃ D, d₂ = fun _ => D := ⟨d₂ 0, funext fun k => by rw [Subsingleton.elim k 0]⟩
          obtain ⟨R₁, rfl⟩ : ∃ R, r₁ = fun _ => R := ⟨r₁ 0, funext fun k => by rw [Subsingleton.elim k 0]⟩
          obtain ⟨R₂, rfl⟩ : ∃ R, r₂ = fun _ => R := ⟨r₂ 0, funext fun k => by rw [Subsingleton.elim k 0]⟩
          subst hS hT
          obtain ⟨e₁, he₁⟩ : ∃ e : Fin (n₁ + p₁) → Fin ((n₁ + n₂) + (p₁ + p₂)), ∀ (x : Fin (n₁ + n₂) → ℝ)
              (u : Fin (p₁ + p₂) → ℝ), (fun i => Fin.append x u (e i)) =
                Fin.append (fun i => x (Fin.castAdd n₂ i)) (fun j => u (Fin.castAdd p₂ j)) := by
            refine ⟨Fin.append (fun i => Fin.castAdd (p₁ + p₂) (Fin.castAdd n₂ i))
              (fun j => Fin.natAdd (n₁ + n₂) (Fin.castAdd p₂ j)), fun x u => ?_⟩
            funext i
            refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
          obtain ⟨e₂, he₂⟩ : ∃ e : Fin (n₂ + p₂) → Fin ((n₁ + n₂) + (p₁ + p₂)), ∀ (x : Fin (n₁ + n₂) → ℝ)
              (u : Fin (p₁ + p₂) → ℝ), (fun i => Fin.append x u (e i)) =
                Fin.append (fun i => x (Fin.natAdd n₁ i)) (fun j => u (Fin.natAdd p₁ j)) := by
            refine ⟨Fin.append (fun i => Fin.castAdd (p₁ + p₂) (Fin.natAdd n₁ i))
              (fun j => Fin.natAdd (n₁ + n₂) (Fin.natAdd p₁ j)), fun x u => ?_⟩
            funext i
            refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
          obtain ⟨MH, hMH⟩ := hmat (H₁ 0) (H₂ 0) e₁ e₂
          obtain ⟨MA, hMA⟩ := hmat (A₁ 0) (A₂ 0) e₁ e₂
          obtain ⟨MB, hMB⟩ := hmat (B₁ 0) (B₂ 0) (Fin.castAdd D₂) (Fin.natAdd D₁)
          obtain ⟨MAL, hMAL⟩ := hmat AL₁ AL₂ e₁ e₂
          obtain ⟨MBL, hMBL⟩ := hmat (BL₁ 0) (BL₂ 0) (Fin.castAdd D₂) (Fin.natAdd D₁)
          let G : NashStackelberg.FollowerGame ((n₁ + n₂) + (p₁ + p₂)) :=
            NashStackelberg.FollowerGame.mk 1 (fun _ => D₁ + D₂) 0 (by intro k v; simp)
              (fun _ => Fin.append (c₁ 0) (c₂ 0)) 0 (fun _ => MH) (fun _ => R₁ + R₂) (fun _ => MA)
              (fun _ => MB) (fun _ => Fin.append (b₁ 0) (b₂ 0))
          refine ⟨p₁ + p₂, G, rfl, fun _ => rfl, rL₁ + rL₂, MAL, fun _ => MBL, Fin.append bL₁ bL₂, ?_⟩
          ext x
          simp only [Set.mem_ofPred_eq, Fin.sum_univ_one, G, hsol]
          constructor
          · rintro ⟨⟨u₁, y₁, h1, hf1, ho1⟩, ⟨u₂, y₂, h2, hf2, ho2⟩⟩
            refine ⟨Fin.append u₁ u₂, fun _ => Fin.append (y₁ 0) (y₂ 0), ?_, ?_, ?_⟩
            · rw [hMAL, hMBL, hadd, hle, he₁, he₂]
              simp only [Fin.append_left, Fin.append_right]
              exact ⟨h1, h2⟩
            · rw [hMA, hMB, hadd, hle, he₁, he₂]
              simp only [Fin.append_left, Fin.append_right]
              exact ⟨hf1, hf2⟩
            · intro v hv
              rw [hMA, hMB, hadd, hle, he₁, he₂] at hv
              simp only [Fin.append_left, Fin.append_right] at hv
              have k1 := ho1 _ hv.1
              have k2 := ho2 _ hv.2
              simp only [hdot, hMH, he₁, he₂, Fin.append_left, Fin.append_right]
              linarith
          · rintro ⟨u, y, h, hf, ho⟩
            rw [hMAL, hMBL, hadd, hle, he₁, he₂] at h
            rw [hMA, hMB, hadd, hle, he₁, he₂] at hf
            refine ⟨⟨fun j => u (Fin.castAdd p₂ j), fun _ => fun i => y 0 (Fin.castAdd D₂ i), h.1, hf.1, ?_⟩,
              ⟨fun j => u (Fin.natAdd p₁ j), fun _ => fun i => y 0 (Fin.natAdd D₁ i), h.2, hf.2, ?_⟩⟩
            · intro v hv
              have k := ho (Fin.append v (fun i => y 0 (Fin.natAdd D₁ i))) (by
                rw [hMA, hMB, hadd, hle, he₁, he₂]
                simp only [Fin.append_left, Fin.append_right]
                exact ⟨hv, hf.2⟩)
              simp only [hdot, hMH, he₁, he₂, Fin.append_left, Fin.append_right] at k
              linarith
            · intro v hv
              have k := ho (Fin.append (fun i => y 0 (Fin.castAdd D₂ i)) v) (by
                rw [hMA, hMB, hadd, hle, he₁, he₂]
                simp only [Fin.append_left, Fin.append_right]
                exact ⟨hf.1, hv⟩)
              simp only [hdot, hMH, he₁, he₂, Fin.append_left, Fin.append_right] at k
              linarith
