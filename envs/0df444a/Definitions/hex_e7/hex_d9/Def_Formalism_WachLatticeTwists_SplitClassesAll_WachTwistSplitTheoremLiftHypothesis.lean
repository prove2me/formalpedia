-- Prove2me | Definitions.hex_e7.hex_d9.Def_Formalism_WachLatticeTwists_SplitClassesAll_WachTwistSplitTheoremLiftHypothesis
-- name    : Formalism_WachLatticeTwists_SplitClassesAll_WachTwistSplitTheoremLiftHypothesis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T18:42:47.343303+00:00
-- url     : https://prove2.me/theorems/e7d966b4-cef9-5701-b7f4-88649f1f9016
-- title:
--   Wach Twist Split Theorem Lift Hypothesis
-- statement:
--   Definitions and structural lemmas for Wach Twist Split Theorem Lift Hypothesis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitClassesAll/WachTwistSplitTheoremLiftHypothesis.lean

import Definitions.hex_6f.hex_8c.Def_Formalism_WachLatticeTwists_SplitClassesAll_WachTwistSplitTheoremLiftCondition
import Definitions.hex_a0.hex_e4.Def_Formalism_WachLatticeTwists_SplitClassesAll_HZeroFromWInputsStatement
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.SplitClassesAll
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS
def WachTwistTheoremAllTwistsLiftHypothesis : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] (X X' : Type)
    (T : Subalgebra O (X → O)) (T' : Subalgebra O (X' → O)) (Z : Set X) (p : X' → X) (q : ℕ)
    (b : Fin q → (X' → O)),
    (∀ f' ∈ T', ∃ a : Fin q → (X → O), (∀ k, a k ∈ T) ∧ f' = ∑ k, (a k ∘ p) * b k) →
    (∀ x ∉ Z, ∀ a : Fin q → O, (∀ x', p x' = x → ∑ k, a k * b k x' = 0) → a = 0) →
    ∀ (d : Type) [Fintype d] [DecidableEq d] (R' : Subalgebra O (X' → Matrix d d (FractionRing O)))
      [IsNoetherian R' R'],
    (∀ (g : Type) [Fintype g] [DecidableEq g] (Θ : Matrix g g R'), ∃ f ∈ T', ∀ x',
      algebraMap O (FractionRing O) (f x') =
        (bigMat (fun r : R' => (r : X' → Matrix d d (FractionRing O)) x') Θ).det) →
    ∀ (Tc : Type) [CommRing Tc] [Algebra Tc R'] [∀ x', Module Tc (EvalSp O d R' x')]
      [∀ x', IsScalarTower Tc R' (EvalSp O d R' x')]
      (G : Type) [Group G] (r : G →* R') (χ : G →* Tcˣ) (E e₁ : R') (δ : Tc)
      (ι : Type) [Fintype ι] [DecidableEq ι] (colIdx : ι → ℕ), Function.Injective colIdx →
    ∀ (D : ℕ → Subgroup G) (j e' : ℕ → ℕ),
      E * E = algebraMap Tc R' δ * E → e₁ * e₁ = e₁ →
    ∀ (π' : X') (ρπ : R' →ₐ[O] Matrix d d O),
      (∀ r : R', (ρπ r).map (algebraMap O (FractionRing O)) = (r : X' → Matrix d d (FractionRing O)) π') →
    ∀ (t : ℕ) (ht : 1 ≤ t) (bl : d → Fin (t + 1)), (∀ r, (ρπ r).BlockTriangular bl) →
    ∀ (ρk : ∀ k : Fin (t + 1), R' →ₐ[O] Matrix {a // bl a = k} {a // bl a = k} O),
      (∀ k, Function.Surjective (ρk k)) → (∀ r k, (ρπ r).toSquareBlock bl k = ρk k r) →
      [∀ k, SMulCommClass R' O (blockRestrictedRepresentationType bl ρk k)] → [∀ k, Module Tc (blockRestrictedRepresentationType bl ρk k)] →
      [∀ k, IsScalarTower Tc R' (blockRestrictedRepresentationType bl ρk k)] → [∀ k, IsScalarTower O R' (blockRestrictedRepresentationType bl ρk k)] →
      (∀ c : Fin (t + 1), c ≠ 0 → Fintype.card {a // bl a = c} = 1) →
    ∀ (sE : Finset G) (tE : G → Tc) (δO : O) (what₂ qs : Finset ℕ)
      (deg : ℕ → ℕ) (s vhE H0 : ℕ∞) (Sha : ℕ → ℕ∞)
      (uT wT : ℕ → ℤ_[ℓ]ˣ) (sT mT dT : ℕ → ℕ) (UT : ℕ → Finset ℤ),
      E = ∑ g ∈ sE, tE g • r g →
    let cols : Finset ℕ := univ.image colIdx
    let eO : ℕ∞ := Module.length O (O ⧸ Ideal.span {(ℓ : O)})
    let cB : ℕ := cBAll ℓ t what₂ sT mT (fun w => padicValNat ℓ (dT w)) UT
    let vδ : ℕ∞ := IsDiscreteValuationRing.addVal O δO
    let N : ℕ∞ := Fintype.card {a // bl a = 0}
    let h0 : ℕ → ℕ∞ := fun w =>
      Module.length O (LinearMap.ker (colDO (O := O) (M := blockRestrictedRepresentationType bl ρk 0) r χ (D w)))
    let c1 : Fin (t + 1) := ⟨1, by omega⟩

    ∀ (L : Type) [AddCommGroup L] [Module R' L] [Module O L] [SMulCommClass R' O L]
      [Module ℤ_[ℓ] L] [IsScalarTower ℤ_[ℓ] O L]
      (tens : L →ₗ[O] KO O →ₗ[O] blockRestrictedRepresentationType bl ρk 0) (v₁ : L) (κ : ∀ l, Fin (j (colIdx l)) → G → L)
      (V : Type) [AddCommGroup V] [Module R' V] [Module O V] [Module (FractionRing O) V]
      [IsScalarTower O (FractionRing O) V] [SMulCommClass R' (FractionRing O) V]
      (iL : L →ₗ[O] V) (qV : V →ₗ[O] blockRestrictedRepresentationType bl ρk 0)
      (Ff : ∀ l, Submodule O (H1z (resRep (uRep O (M := L) r χ) (D (colIdx l)))))
      (κz : ∀ l, Fin (j (colIdx l)) → coZ1s (resRep (uRep O (M := L) r χ) (D (colIdx l))))
      (HcG : ∀ c, Submodule O (H1z (uRep O (M := blockRestrictedRepresentationType bl ρk c) r χ)))
      (Hc F : ∀ c w, Submodule O (H1z (resRep (uRep O (M := blockRestrictedRepresentationType bl ρk c) r χ) (D w))))
      (Vo VS : Type) (Io : Vo → Subgroup G) (IS : VS → Subgroup G) (ε : G →* Oˣ)
      (T₁ T₂ : Type) [AddCommGroup T₁] [Module O T₁] [AddCommGroup T₂] [Module O T₂]
      (ρ₁ : Representation O G T₁) (ρ₂ : Representation O G T₂) (inc : T₁ →ₗ[O] R')
      (π : T₁ →ₗ[O] T₂) (γ : T₂ →ₗ[O] blockRestrictedRepresentationType bl ρk 0 →ₗ[O] KO O) (lam : blockRestrictedRepresentationType bl ρk 0 →ₗ[O] KO O)
      (Cs : ℕ → Type) [∀ w, AddCommGroup (Cs w)] [∀ w, Module O (Cs w)]
      (cls : ∀ w, (D w → T₂) → Cs w) (pr : ∀ w, Hc 0 w →ₗ[O] Cs w →ₗ[O] KO O)
      (Fs Im : ∀ w, Submodule O (Cs w))
      (I : ∀ w, Subgroup (D w)) (γQ : ∀ w, D w) (ζ : ℕ → Tc)
      (ζO : ℕ → O) (nQ : ∀ w, D w → ℕ) (u : ι → G → O)
      (rr : ℕ → Tc) (gI : G) (s₀ : ℕ) (u₁ y : Oˣ)

      (HW HV₂ : ℕ → Type) [∀ w, AddCommGroup (HW w)] [∀ w, Module (FractionRing O) (HW w)]
      [∀ w, Module O (HW w)] [∀ w, IsScalarTower O (FractionRing O) (HW w)]
      [∀ w, AddCommGroup (HV₂ w)] [∀ w, Module (FractionRing O) (HV₂ w)]
      [∀ w, Module O (HV₂ w)] [∀ w, IsScalarTower O (FractionRing O) (HV₂ w)]
      (qW : ∀ w, HW w →ₗ[O] Hc 0 w) (jT : ∀ w, Cs w →ₗ[O] HV₂ w)
      (pairW : ∀ w, HW w →ₗ[FractionRing O] HV₂ w →ₗ[FractionRing O] FractionRing O)
      (HfW : ∀ w, Submodule (FractionRing O) (HW w))
      (Hf₂ : ∀ w, Submodule (FractionRing O) (HV₂ w)),

    ∀ (Pe : Type) [AddCommGroup Pe] [Module R' Pe] [Module O Pe] [SMulCommClass R' O Pe]
      [Module ℤ_[ℓ] Pe] [IsScalarTower ℤ_[ℓ] O Pe]
      (ince : Pe →ₗ[R'] R') (eve : Pe →ₗ[O] L) (heve : ∀ a, eve a = ince a • v₁)
      (PE : Type) [AddCommGroup PE] [Module R' PE] [Module O PE] [SMulCommClass R' O PE]
      [Module ℤ_[ℓ] PE] [IsScalarTower ℤ_[ℓ] O PE]
      (incE : PE →ₗ[R'] R') (evE : PE →ₗ[O] ↥(Ideal.span {δO}))
      (hevE : ∀ g a, evE (uElt r χ g • a) = evE a)
      (Hfe₁ : ∀ l : ι, Submodule O (H1z (resRep (uRep O (M := Pe) r χ) (D (colIdx l)))))
      (HfE₁ : ∀ l : ι, Submodule O (H1z (resRep (uRep O (M := PE) r χ) (D (colIdx l)))))
      (HfE₂ : ∀ l : ι,
        Submodule O (H1z (Representation.trivial O (D (colIdx l)) ↥(Ideal.span {δO}))))
      (uz : ∀ l : ι, coZ1s (Representation.trivial O (D (colIdx l)) ↥(Ideal.span {δO}))),

    ¬ IsUnit (ℓ : O) → 1 ≤ s₀ → (ℓ = 2 → 2 ≤ s₀) →
    ((ε gI : Oˣ) : O) - 1 = (ℓ : O) ^ s₀ * (y : O) →
    δ = ∏ i ∈ Finset.Ioo 0 t, (rr 0 - rr i) →
    δO = ∏ i ∈ Finset.Ioo 0 t, ((u₁ : O) - (u₁ : O) * (((ε gI)⁻¹ ^ i : Oˣ) : O)) →
    (∀ (c : Fin (t + 1)) (i : ℕ), i < t → ∀ m : blockRestrictedRepresentationType bl ρk c,
      rr i • m = ((u₁ : O) * (((ε gI)⁻¹ ^ i : Oˣ) : O)) • m) →

    Function.Surjective eve → Function.Surjective evE → (∀ a, ∃ c : R', incE a = c * E) →
    (∀ a (m : blockRestrictedRepresentationType bl ρk c1), incE a • m = ((evE a : ↥(Ideal.span {δO})) : O) • m) →

    (∀ l (g : D (colIdx l)),
      (((uz l : D (colIdx l) → ↥(Ideal.span {δO})) g : ↥(Ideal.span {δO})) : O) = δO * u l g) →
    (∀ l, Submodule.mkQ _ (uz l) ∈ HfE₂ l) →

    (∀ l, SrcNO2 ℓ (Hfe₁ l) (Ff l)
      (mapH1 _ _ eve (ev_equiv r χ (D (colIdx l)) ince v₁ eve heve)) (e' (colIdx l))) →
    (∀ l, SrcNO2 ℓ (HfE₁ l) (HfE₂ l)
      (mapH1 _ _ evE (ev_equiv_triv r χ (D (colIdx l)) evE hevE)) (e' (colIdx l))) →

    (∀ x', p x' ∉ Z →
      ∃ δx : FractionRing O, δx ≠ 0 ∧ (∀ v : EvalSp O d R' x', δ • v = δx • v) ∧
      Module.finrank (FractionRing O)
        (LinearMap.range (DistribSMul.toLinearMap (FractionRing O) (EvalSp O d R' x') E)) = 1 ∧
      Module.finrank (FractionRing O)
        (LinearMap.range (DistribSMul.toLinearMap (FractionRing O) (EvalSp O d R' x') e₁)) = 1 ∧
      (∀ η ∈ LinearMap.range (DistribSMul.toLinearMap (FractionRing O) (EvalSp O d R' x') E), η ≠ 0 →
        ∃ g : G, ((((χ g)⁻¹ : Tcˣ) : Tc) • r g) • η ≠ η) ∧
      (∀ l, ∃ Lx : Submodule (FractionRing O) (D (colIdx l) → EvalSp O d R' x'),
        LinearMap.range (colD (K := FractionRing O) (V := EvalSp O d R' x') r χ (D (colIdx l))) ≤ Lx ∧
        (∀ (f : Pe →ₗ[R'] EvalSp O d R' x')
          (z : coZ1s (resRep (uRep O (M := Pe) r χ) (D (colIdx l)))), Submodule.mkQ _ z ∈ Hfe₁ l →
          (fun g : D (colIdx l) => f ((z : D (colIdx l) → Pe) g)) ∈ Lx) ∧
        (∀ (f : PE →ₗ[R'] EvalSp O d R' x')
          (z : coZ1s (resRep (uRep O (M := PE) r χ) (D (colIdx l)))), Submodule.mkQ _ z ∈ HfE₁ l →
          (fun g : D (colIdx l) => f ((z : D (colIdx l) → PE) g)) ∈ Lx) ∧
        Module.rank (FractionRing O)
            (Lx ⧸ (LinearMap.range
              (colD (K := FractionRing O) (V := EvalSp O d R' x') r χ (D (colIdx l)))).comap
              Lx.subtype) ≤
          (j (colIdx l) + Module.finrank (FractionRing O)
            (LinearMap.ker
              (colD (K := FractionRing O) (V := EvalSp O d R' x') r χ (D (colIdx l)))) : ℕ))) →

    (∀ m : blockRestrictedRepresentationType bl ρk 0, E • m = 0) →
    (∀ m : blockRestrictedRepresentationType bl ρk 0, (∑ g ∈ sE, tE g * ((χ g : Tcˣ) : Tc)) • m = δO • m) →
    Nonempty (↥(LinearMap.range (DistribSMul.toLinearMap O (blockRestrictedRepresentationType bl ρk 0) e₁)) ≃ₗ[O] KO O) →
    InRhoFix (blockRestrictedRepresentationType bl ρk 0) r χ E e₁ colIdx D j what₂ s tens v₁ κ iL qV Ff κz (HcG 0) (Hc 0) (F 0)
      Io ε ρ₁ ρ₂ inc π γ lam cls pr Fs Im →

    (∀ w ∈ what₂, BKIn (Hc 0 w) (qW w) (jT w) (pr w) (pairW w) (HfW w) (Hf₂ w) (F 0 w) (Fs w)) →

    (∀ c : Fin (t + 1), 2 ≤ (c : ℕ) →
      (∀ m : blockRestrictedRepresentationType bl ρk c, e₁ • m = 0) ∧ (∀ m : blockRestrictedRepresentationType bl ρk c, E • m = 0) ∧
      (∀ m : blockRestrictedRepresentationType bl ρk c, (∑ g ∈ sE, tE g * ((χ g : Tcˣ) : Tc)) • m = δO • m) ∧
      (∀ w ∈ cols, Module.length O
        (LinearMap.ker (colDO (O := O) (M := blockRestrictedRepresentationType bl ρk c) r χ (D w))) ≤ H0) ∧
      (∀ w ∈ what₂, RowInW ℓ (blockRestrictedRepresentationType bl ρk c) r χ E (D w) (Hc c w) (F c w) (uT w) (wT w) (sT w) (mT w)
        ((c : ℕ) - 1) (dT w) (UT w) (deg w)) ∧
      InChiFix (blockRestrictedRepresentationType bl ρk c) r χ E colIdx D what₂ qs
        (Sha ((c : ℕ) - 1)) (HcG c) (Hc c) (F c) Io IS I γQ ζ ζO nQ) →

    ((∀ g (m : blockRestrictedRepresentationType bl ρk c1), uElt r χ g • m = m) ∧ (∀ m : blockRestrictedRepresentationType bl ρk c1, e₁ • m = 0) ∧
     (∀ m : blockRestrictedRepresentationType bl ρk c1, E • m = δO • m) ∧
     (∀ l, ∀ g ∈ I (colIdx l), u l (g : G) = 0) ∧ (∀ l, ∃ g ∈ D (colIdx l), u l g = 1) ∧
     (∀ l, unrH1 (resRep (uRep O (M := blockRestrictedRepresentationType bl ρk c1) r χ) (D (colIdx l))) (I (colIdx l)) ≤
       F c1 (colIdx l)) ∧
     (∀ w ∈ what₂, RowInW ℓ (blockRestrictedRepresentationType bl ρk c1) r χ E (D w) (Hc c1 w) (F c1 w) (uT w) (wT w) (sT w) (mT w)
       0 (dT w) (UT w) (deg w)) ∧
     InChiFix (blockRestrictedRepresentationType bl ρk c1) r χ E colIdx D what₂ qs vhE
       (HcG c1) (Hc c1) (F c1) Io IS I γQ ζ ζO nQ) →

    (∀ (Kc : ∀ l, Fin (j (colIdx l)) → G → R') (k0 : ι → G → R'),
      (∀ l, SpecK r χ (D (colIdx l)) ince v₁ (Hfe₁ l) ℓ (e' (colIdx l)) (κ l) (Kc l)) →
      (∀ l, Speck (blockRestrictedRepresentationType bl ρk c1) r χ E δO (D (colIdx l)) incE (HfE₁ l) ℓ (e' (colIdx l)) (u l)
        (k0 l)) →
      (∃ (g₀ : ℕ)
        (n : Fin g₀ → ColNNJ r χ E e₁ δ (fun l => D (colIdx l)) (fun l => j (colIdx l)) Kc k0),
        Submodule.span R' (Set.range n) = ⊤ ∧
        ((g₀ * ∑ k : Fin (t + 1), Fintype.card {a // bl a = k} : ℕ) : Cardinal) <
          Cardinal.mk (IsLocalRing.ResidueField O)) ∧
      ∀ (c : Fin (t + 1)) φ, Submodule.mkQ _ (colPsi (O := O) (M := blockRestrictedRepresentationType bl ρk c) r χ E e₁ δ
        (fun l => D (colIdx l)) (fun l => j (colIdx l)) Kc k0 φ) ∈ HcG c) →
    (vcc T Z (p π') ≤
      ∑ w ∈ what₂, Module.length O (Fs w ⧸ (Im w).comap (Fs w).subtype) +
        ∑ w ∈ cols, (eO * (e' w : ℕ∞) + (j w : ℕ∞) * (eO * (e' w : ℕ∞) + vδ) + 2 * vδ + h0 w) + s +
        ∑ e ∈ Finset.Ioo 0 t, Sha e + vhE +
        (t : ℕ∞) * eO * (cB : ℕ∞) * ∑ w ∈ what₂, ((deg w : ℕ∞) + 2) +
        4 * (N + t) * ((cols.card : ℕ∞) + 1) * vδ +
        (t : ℕ∞) * (cols.card : ℕ∞) * H0 + (t : ℕ∞) * ∑ w ∈ qs, IsDiscreteValuationRing.addVal O (ζO w - 1)) ∧
    vδ = eO * ((∑ i ∈ Finset.Ioo 0 t, (s₀ + padicValNat ℓ i) : ℕ) : ℕ∞) ∧
    vδ ≤ eO * ((t * s₀ + padicValNat ℓ t.factorial : ℕ) : ℕ∞)
def WachTwistSplitTheoremLiftHypothesis : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] (X X' : Type)
    (T : Subalgebra O (X → O)) (T' : Subalgebra O (X' → O)) (Z : Set X) (p : X' → X) (q : ℕ)
    (b : Fin q → (X' → O)),
    (∀ f' ∈ T', ∃ a : Fin q → (X → O), (∀ k, a k ∈ T) ∧ f' = ∑ k, (a k ∘ p) * b k) →
    (∀ x ∉ Z, ∀ a : Fin q → O, (∀ x', p x' = x → ∑ k, a k * b k x' = 0) → a = 0) →
    ∀ (d : Type) [Fintype d] [DecidableEq d] (R' : Subalgebra O (X' → Matrix d d (FractionRing O)))
      [IsNoetherian R' R'],
    (∀ (g : Type) [Fintype g] [DecidableEq g] (Θ : Matrix g g R'), ∃ f ∈ T', ∀ x',
      algebraMap O (FractionRing O) (f x') =
        (bigMat (fun r : R' => (r : X' → Matrix d d (FractionRing O)) x') Θ).det) →
    ∀ (Tc : Type) [CommRing Tc] [Algebra Tc R'] [∀ x', Module Tc (EvalSp O d R' x')]
      [∀ x', IsScalarTower Tc R' (EvalSp O d R' x')]
      (G : Type) [Group G] (r : G →* R') (χ : G →* Tcˣ) (E e₁ : R') (δ : Tc)
      (ι : Type) [Fintype ι] [DecidableEq ι] (colIdx : ι → ℕ), Function.Injective colIdx →
    ∀ (D : ℕ → Subgroup G) (j e' : ℕ → ℕ),
      E * E = algebraMap Tc R' δ * E → e₁ * e₁ = e₁ →
    ∀ (π' : X') (ρπ : R' →ₐ[O] Matrix d d O),
      (∀ r : R', (ρπ r).map (algebraMap O (FractionRing O)) = (r : X' → Matrix d d (FractionRing O)) π') →
    ∀ (t : ℕ) (ht : 1 ≤ t) (bl : d → Fin (t + 1)), (∀ r, (ρπ r).BlockTriangular bl) →
    ∀ (ρk : ∀ k : Fin (t + 1), R' →ₐ[O] Matrix {a // bl a = k} {a // bl a = k} O),
      (∀ k, Function.Surjective (ρk k)) → (∀ r k, (ρπ r).toSquareBlock bl k = ρk k r) →
      [∀ k, SMulCommClass R' O (blockRestrictedRepresentationType bl ρk k)] → [∀ k, Module Tc (blockRestrictedRepresentationType bl ρk k)] →
      [∀ k, IsScalarTower Tc R' (blockRestrictedRepresentationType bl ρk k)] → [∀ k, IsScalarTower O R' (blockRestrictedRepresentationType bl ρk k)] →
      (∀ c : Fin (t + 1), c ≠ 0 → Fintype.card {a // bl a = c} = 1) →
    ∀ (sE : Finset G) (tE : G → Tc) (δO : O) (what₂ qs : Finset ℕ)
      (deg : ℕ → ℕ) (s vhE H0 : ℕ∞) (Sha : ℕ → ℕ∞)
      (uT wT : ℕ → ℤ_[ℓ]ˣ) (sT mT dT : ℕ → ℕ) (UT : ℕ → Finset ℤ),
      E = ∑ g ∈ sE, tE g • r g →
    let cols : Finset ℕ := univ.image colIdx
    let eO : ℕ∞ := Module.length O (O ⧸ Ideal.span {(ℓ : O)})
    let cB : ℕ := cBAll ℓ t what₂ sT mT (fun w => padicValNat ℓ (dT w)) UT
    let vδ : ℕ∞ := IsDiscreteValuationRing.addVal O δO
    let N : ℕ∞ := Fintype.card {a // bl a = 0}
    let h0 : ℕ → ℕ∞ := fun w =>
      Module.length O (LinearMap.ker (colDO (O := O) (M := blockRestrictedRepresentationType bl ρk 0) r χ (D w)))
    let c1 : Fin (t + 1) := ⟨1, by omega⟩

    ∀ (L : Type) [AddCommGroup L] [Module R' L] [Module O L] [SMulCommClass R' O L]
      [Module ℤ_[ℓ] L] [IsScalarTower ℤ_[ℓ] O L]
      (tens : L →ₗ[O] KO O →ₗ[O] blockRestrictedRepresentationType bl ρk 0) (v₁ : L) (κ : ∀ l, Fin (j (colIdx l)) → G → L)
      (V : Type) [AddCommGroup V] [Module R' V] [Module O V] [Module (FractionRing O) V]
      [IsScalarTower O (FractionRing O) V] [SMulCommClass R' (FractionRing O) V]
      (iL : L →ₗ[O] V) (qV : V →ₗ[O] blockRestrictedRepresentationType bl ρk 0)
      (Ff : ∀ l, Submodule O (H1z (resRep (uRep O (M := L) r χ) (D (colIdx l)))))
      (κz : ∀ l, Fin (j (colIdx l)) → coZ1s (resRep (uRep O (M := L) r χ) (D (colIdx l))))
      (HcG : ∀ c, Submodule O (H1z (uRep O (M := blockRestrictedRepresentationType bl ρk c) r χ)))
      (Hc F : ∀ c w, Submodule O (H1z (resRep (uRep O (M := blockRestrictedRepresentationType bl ρk c) r χ) (D w))))
      (Vo VS : Type) (Io : Vo → Subgroup G) (IS : VS → Subgroup G) (ε : G →* Oˣ)
      (T₁ T₂ : Type) [AddCommGroup T₁] [Module O T₁] [AddCommGroup T₂] [Module O T₂]
      (ρ₁ : Representation O G T₁) (ρ₂ : Representation O G T₂) (inc : T₁ →ₗ[O] R')
      (π : T₁ →ₗ[O] T₂) (γ : T₂ →ₗ[O] blockRestrictedRepresentationType bl ρk 0 →ₗ[O] KO O) (lam : blockRestrictedRepresentationType bl ρk 0 →ₗ[O] KO O)
      (Cs : ℕ → Type) [∀ w, AddCommGroup (Cs w)] [∀ w, Module O (Cs w)]
      [∀ w, Module ℤ_[ℓ] (Cs w)] [∀ w, IsScalarTower ℤ_[ℓ] O (Cs w)]
      (cls : ∀ w, (D w → T₂) → Cs w) (pr : ∀ w, Hc 0 w →ₗ[O] Cs w →ₗ[O] KO O)
      (Fs Im : ∀ w, Submodule O (Cs w))
      (I : ∀ w, Subgroup (D w)) (γQ : ∀ w, D w) (ζ : ℕ → Tc)
      (ζO : ℕ → O) (nQ : ∀ w, D w → ℕ) (u : ι → G → O)
      (rr : ℕ → Tc) (gI : G) (s₀ : ℕ) (u₁ y : Oˣ)

      (HW HV₂ : ℕ → Type) [∀ w, AddCommGroup (HW w)] [∀ w, Module (FractionRing O) (HW w)]
      [∀ w, Module O (HW w)] [∀ w, IsScalarTower O (FractionRing O) (HW w)]
      [∀ w, AddCommGroup (HV₂ w)] [∀ w, Module (FractionRing O) (HV₂ w)]
      [∀ w, Module O (HV₂ w)] [∀ w, IsScalarTower O (FractionRing O) (HV₂ w)]
      (qW : ∀ w, HW w →ₗ[O] Hc 0 w) (jT : ∀ w, Cs w →ₗ[O] HV₂ w)
      (pairW : ∀ w, HW w →ₗ[FractionRing O] HV₂ w →ₗ[FractionRing O] FractionRing O)
      (HfW : ∀ w, Submodule (FractionRing O) (HW w))
      (Hf₂ : ∀ w, Submodule (FractionRing O) (HV₂ w)),

    ∀ (Pe : Type) [AddCommGroup Pe] [Module R' Pe] [Module O Pe] [SMulCommClass R' O Pe]
      [Module ℤ_[ℓ] Pe] [IsScalarTower ℤ_[ℓ] O Pe]
      (ince : Pe →ₗ[R'] R') (eve : Pe →ₗ[O] L) (heve : ∀ a, eve a = ince a • v₁)
      (PE : Type) [AddCommGroup PE] [Module R' PE] [Module O PE] [SMulCommClass R' O PE]
      [Module ℤ_[ℓ] PE] [IsScalarTower ℤ_[ℓ] O PE]
      (incE : PE →ₗ[R'] R') (evE : PE →ₗ[O] ↥(Ideal.span {δO}))
      (hevE : ∀ g a, evE (uElt r χ g • a) = evE a)
      (Hfe₁ : ∀ l : ι, Submodule O (H1z (resRep (uRep O (M := Pe) r χ) (D (colIdx l)))))
      (HfE₁ : ∀ l : ι, Submodule O (H1z (resRep (uRep O (M := PE) r χ) (D (colIdx l)))))
      (HfE₂ : ∀ l : ι,
        Submodule O (H1z (Representation.trivial O (D (colIdx l)) ↥(Ideal.span {δO}))))
      (uz : ∀ l : ι, coZ1s (Representation.trivial O (D (colIdx l)) ↥(Ideal.span {δO}))),

    ¬ IsUnit (ℓ : O) → 1 ≤ s₀ → (ℓ = 2 → 2 ≤ s₀) →
    ((ε gI : Oˣ) : O) - 1 = (ℓ : O) ^ s₀ * (y : O) →
    δ = ∏ i ∈ Finset.Ioo 0 t, (rr 0 - rr i) →
    δO = ∏ i ∈ Finset.Ioo 0 t, ((u₁ : O) - (u₁ : O) * (((ε gI)⁻¹ ^ i : Oˣ) : O)) →
    (∀ (c : Fin (t + 1)) (i : ℕ), i < t → ∀ m : blockRestrictedRepresentationType bl ρk c,
      rr i • m = ((u₁ : O) * (((ε gI)⁻¹ ^ i : Oˣ) : O)) • m) →

    Function.Surjective eve → Function.Surjective evE → (∀ a, ∃ c : R', incE a = c * E) →
    (∀ a (m : blockRestrictedRepresentationType bl ρk c1), incE a • m = ((evE a : ↥(Ideal.span {δO})) : O) • m) →

    (∀ l (g : D (colIdx l)),
      (((uz l : D (colIdx l) → ↥(Ideal.span {δO})) g : ↥(Ideal.span {δO})) : O) = δO * u l g) →
    (∀ l, Submodule.mkQ _ (uz l) ∈ HfE₂ l) →

    (∀ l, SrcNO2 ℓ (Hfe₁ l) (Ff l)
      (mapH1 _ _ eve (ev_equiv r χ (D (colIdx l)) ince v₁ eve heve)) (e' (colIdx l))) →
    (∀ l, SrcNO2 ℓ (HfE₁ l) (HfE₂ l)
      (mapH1 _ _ evE (ev_equiv_triv r χ (D (colIdx l)) evE hevE)) (e' (colIdx l))) →

    (∀ x', p x' ∉ Z →
      ∃ δx : FractionRing O, δx ≠ 0 ∧ (∀ v : EvalSp O d R' x', δ • v = δx • v) ∧
      Module.finrank (FractionRing O)
        (LinearMap.range (DistribSMul.toLinearMap (FractionRing O) (EvalSp O d R' x') E)) = 1 ∧
      Module.finrank (FractionRing O)
        (LinearMap.range (DistribSMul.toLinearMap (FractionRing O) (EvalSp O d R' x') e₁)) = 1 ∧
      (∀ η ∈ LinearMap.range (DistribSMul.toLinearMap (FractionRing O) (EvalSp O d R' x') E), η ≠ 0 →
        ∃ g : G, ((((χ g)⁻¹ : Tcˣ) : Tc) • r g) • η ≠ η) ∧
      (∀ l, ∃ Lx : Submodule (FractionRing O) (D (colIdx l) → EvalSp O d R' x'),
        LinearMap.range (colD (K := FractionRing O) (V := EvalSp O d R' x') r χ (D (colIdx l))) ≤ Lx ∧
        (∀ (f : Pe →ₗ[R'] EvalSp O d R' x')
          (z : coZ1s (resRep (uRep O (M := Pe) r χ) (D (colIdx l)))), Submodule.mkQ _ z ∈ Hfe₁ l →
          (fun g : D (colIdx l) => f ((z : D (colIdx l) → Pe) g)) ∈ Lx) ∧
        (∀ (f : PE →ₗ[R'] EvalSp O d R' x')
          (z : coZ1s (resRep (uRep O (M := PE) r χ) (D (colIdx l)))), Submodule.mkQ _ z ∈ HfE₁ l →
          (fun g : D (colIdx l) => f ((z : D (colIdx l) → PE) g)) ∈ Lx) ∧
        Module.rank (FractionRing O)
            (Lx ⧸ (LinearMap.range
              (colD (K := FractionRing O) (V := EvalSp O d R' x') r χ (D (colIdx l)))).comap
              Lx.subtype) ≤
          (j (colIdx l) + Module.finrank (FractionRing O)
            (LinearMap.ker
              (colD (K := FractionRing O) (V := EvalSp O d R' x') r χ (D (colIdx l)))) : ℕ))) →

    (∀ m : blockRestrictedRepresentationType bl ρk 0, E • m = 0) →
    (∀ m : blockRestrictedRepresentationType bl ρk 0, (∑ g ∈ sE, tE g * ((χ g : Tcˣ) : Tc)) • m = δO • m) →
    Nonempty (↥(LinearMap.range (DistribSMul.toLinearMap O (blockRestrictedRepresentationType bl ρk 0) e₁)) ≃ₗ[O] KO O) →
    InRhoFix (blockRestrictedRepresentationType bl ρk 0) r χ E e₁ colIdx D j what₂ s tens v₁ κ iL qV Ff κz (HcG 0) (Hc 0) (F 0)
      Io ε ρ₁ ρ₂ inc π γ lam cls pr Fs Im →

    (∀ w ∈ what₂, BKIn (Hc 0 w) (qW w) (jT w) (pr w) (pairW w) (HfW w) (Hf₂ w) (F 0 w) (Fs w)) →

    (∀ c : Fin (t + 1), 2 ≤ (c : ℕ) →
      (∀ m : blockRestrictedRepresentationType bl ρk c, e₁ • m = 0) ∧ (∀ m : blockRestrictedRepresentationType bl ρk c, E • m = 0) ∧
      (∀ m : blockRestrictedRepresentationType bl ρk c, (∑ g ∈ sE, tE g * ((χ g : Tcˣ) : Tc)) • m = δO • m) ∧
      (∀ w ∈ cols, Module.length O
        (LinearMap.ker (colDO (O := O) (M := blockRestrictedRepresentationType bl ρk c) r χ (D w))) ≤ H0) ∧
      (∀ w ∈ what₂, RowInW ℓ (blockRestrictedRepresentationType bl ρk c) r χ E (D w) (Hc c w) (F c w) (uT w) (wT w) (sT w) (mT w)
        ((c : ℕ) - 1) (dT w) (UT w) (deg w)) ∧
      InChiFix (blockRestrictedRepresentationType bl ρk c) r χ E colIdx D what₂ qs
        (Sha ((c : ℕ) - 1)) (HcG c) (Hc c) (F c) Io IS I γQ ζ ζO nQ) →

    ((∀ g (m : blockRestrictedRepresentationType bl ρk c1), uElt r χ g • m = m) ∧ (∀ m : blockRestrictedRepresentationType bl ρk c1, e₁ • m = 0) ∧
     (∀ m : blockRestrictedRepresentationType bl ρk c1, E • m = δO • m) ∧
     (∀ l, ∀ g ∈ I (colIdx l), u l (g : G) = 0) ∧ (∀ l, ∃ g ∈ D (colIdx l), u l g = 1) ∧
     (∀ l, unrH1 (resRep (uRep O (M := blockRestrictedRepresentationType bl ρk c1) r χ) (D (colIdx l))) (I (colIdx l)) ≤
       F c1 (colIdx l)) ∧
     (∀ w ∈ what₂, RowInW ℓ (blockRestrictedRepresentationType bl ρk c1) r χ E (D w) (Hc c1 w) (F c1 w) (uT w) (wT w) (sT w) (mT w)
       0 (dT w) (UT w) (deg w)) ∧
     InChiFix (blockRestrictedRepresentationType bl ρk c1) r χ E colIdx D what₂ qs vhE
       (HcG c1) (Hc c1) (F c1) Io IS I γQ ζ ζO nQ) →

    (∀ (Kc : ∀ l, Fin (j (colIdx l)) → G → R') (k0 : ι → G → R'),
      (∀ l, SpecK r χ (D (colIdx l)) ince v₁ (Hfe₁ l) ℓ (e' (colIdx l)) (κ l) (Kc l)) →
      (∀ l, Speck (blockRestrictedRepresentationType bl ρk c1) r χ E δO (D (colIdx l)) incE (HfE₁ l) ℓ (e' (colIdx l)) (u l)
        (k0 l)) →
      (∃ (g₀ : ℕ)
        (n : Fin g₀ → ColNNJ r χ E e₁ δ (fun l => D (colIdx l)) (fun l => j (colIdx l)) Kc k0),
        Submodule.span R' (Set.range n) = ⊤ ∧
        ((g₀ * ∑ k : Fin (t + 1), Fintype.card {a // bl a = k} : ℕ) : Cardinal) <
          Cardinal.mk (IsLocalRing.ResidueField O)) ∧
      ∀ (c : Fin (t + 1)) φ, Submodule.mkQ _ (colPsi (O := O) (M := blockRestrictedRepresentationType bl ρk c) r χ E e₁ δ
        (fun l => D (colIdx l)) (fun l => j (colIdx l)) Kc k0 φ) ∈ HcG c) →

    ∀ (conj : ℕ → ℕ) (nlam : ℕ → ℕ) (m : ℕ)
      (cloudC lowsC cloudR lowsR : ∀ w, Fin (nlam w) → Multiset ℤ) (h0C h0R : ℕ → ℕ)
      (V₂ : Type) [AddCommGroup V₂] [Module O V₂] [Module (FractionRing O) V₂]
      [IsScalarTower O (FractionRing O) V₂] (ρV : Representation O G V₂)
      (ρA : Representation O G ({a // bl a = 0} → KO O)) (iV : T₂ →ₗ[O] V₂)
      (qA : V₂ →ₗ[O] ({a // bl a = 0} → KO O)) (Zc : ∀ w, Submodule O (D w → T₂))
      (clsV : ∀ w, (D w → V₂) → HV₂ w)
      (H₁ : ℕ → Type) [∀ w, AddCommGroup (H₁ w)] [∀ w, Module O (H₁ w)]
      [∀ w, Module ℤ_[ℓ] (H₁ w)] [∀ w, IsScalarTower ℤ_[ℓ] O (H₁ w)]
      (Hf₁ : ∀ w, Submodule O (H₁ w)) (gR : ∀ w, H₁ w →ₗ[O] Cs w)
      (τH : ∀ w, Fin (nlam w)) (DatH : ℕ → InvariantsCohomologyData ℓ)
      (bH : ∀ w, (DatH w).M →+ ({a // bl a = 0} → KO O)) (wH : ℕ → ℤ_[ℓ]ˣ) (mH : ℕ → ℕ),

    what₂ = cols.image conj →

    IsLatSeq ρ₂ ρV ρA iV qA →

    (∀ w ∈ cols, IsClassMap (resRep ρ₂ (D (conj w))) (Zc (conj w)) (cls (conj w)) (Fs (conj w))) →

    (∀ w ∈ cols, ∀ a ∈ Zc (conj w),
      jT (conj w) (cls (conj w) a) = clsV (conj w) (fun g => iV (a g)) ∧
      (clsV (conj w) (fun g => iV (a g)) = 0 →
        (fun g => iV (a g)) ∈ coB1 (resRep ρV (D (conj w))))) →

    (∀ w ∈ cols, Im (conj w) = (Hf₁ (conj w)).map (gR (conj w)) ∧
      SrcNO2 ℓ (Hf₁ (conj w)) (Fs (conj w)) (gR (conj w)) (e' w)) →

    (∀ w ∈ cols,
      (∀ z : {a // bl a = 0} → KO O, (∀ g ∈ D (conj w), ρA g z = z) → ∃ x, bH w x = z) ∧
      hZeroFromWJumps (DatH w) (wH w) (mH w) (cloudR w (τH w) + lowsR w (τH w))) →

    (∀ w ∈ cols, (∀ τ, ∀ u ∈ cloudC w τ, 0 < u) ∧ (∀ τ, Multiset.card (lowsC w τ) ≤ m) ∧
       j w = h0C w + ∑ τ, Formalism.RepresentationBoundsCohomology.negCount (cloudC w τ + lowsC w τ) ∧ h0C w = 0) →

    (∀ w ∈ cols, (∀ τ, ∀ u ∈ cloudR w τ, u < 0) ∧ (∀ τ, Multiset.card (lowsR w τ) ≤ m) ∧
       Module.Finite (FractionRing O) (Hf₂ (conj w)) ∧
       Module.finrank (FractionRing O) (Hf₂ (conj w)) =
         h0R w + ∑ τ, Formalism.RepresentationBoundsCohomology.negCount ((cloudR w τ + lowsR w τ).map (fun u => -u - 1)) ∧
       h0R w = 0) →
    (∀ w ∈ cols, j w ≤ nlam w * m) ∧
    (∀ w ∈ cols, Module.finrank (FractionRing O) (Hf₂ (conj w)) ≤ nlam w * m) ∧
    (∀ w ∈ cols,
      (∑ τ, Formalism.RepresentationBoundsCohomology.negCount ((cloudR w τ + lowsR w τ).map (fun u => -u - 1))) =
        (∑ τ, Formalism.RepresentationBoundsCohomology.negCount (cloudC w τ + lowsC w τ)) →
      Module.finrank (FractionRing O) (Hf₂ (conj w)) = j w) ∧
    (∀ w ∈ cols, Module.length O (Fs (conj w) ⧸ (Im (conj w)).comap (Fs (conj w)).subtype) ≤
      ((Module.finrank (FractionRing O) (Hf₂ (conj w)) : ℕ) : ℕ∞) * ((e' w : ℕ∞) * eO) +
        N * ((c0 ℓ (mH w) (jumpsDualTwist (cloudR w (τH w) + lowsR w (τH w))) : ℕ∞) * eO)) ∧
    (∀ w ∈ cols, Module.length O (Fs (conj w) ⧸ (Im (conj w)).comap (Fs (conj w)).subtype) ≤
      ((nlam w * m : ℕ) : ℕ∞) * ((e' w : ℕ∞) * eO) +
        N * ((c0 ℓ (mH w) (jumpsDualTwist (cloudR w (τH w) + lowsR w (τH w))) : ℕ∞) * eO)) ∧
    (vcc T Z (p π') ≤
      ∑ w ∈ cols, (eO * (e' w : ℕ∞) + (j w : ℕ∞) * (eO * (e' w : ℕ∞) + vδ) + 2 * vδ +
          h0 w + ((Module.finrank (FractionRing O) (Hf₂ (conj w)) : ℕ) : ℕ∞) * ((e' w : ℕ∞) * eO) +
          N * ((c0 ℓ (mH w) (jumpsDualTwist (cloudR w (τH w) + lowsR w (τH w))) : ℕ∞) * eO)) + s +
        ∑ e ∈ Finset.Ioo 0 t, Sha e + vhE +
        (t : ℕ∞) * eO * (cB : ℕ∞) * ∑ w ∈ what₂, ((deg w : ℕ∞) + 2) +
        4 * (N + t) * ((cols.card : ℕ∞) + 1) * vδ +
        (t : ℕ∞) * (cols.card : ℕ∞) * H0 + (t : ℕ∞) * ∑ w ∈ qs, IsDiscreteValuationRing.addVal O (ζO w - 1)) ∧
    (vcc T Z (p π') ≤
      ∑ w ∈ cols, (eO * (e' w : ℕ∞) + ((nlam w * m : ℕ) : ℕ∞) * (eO * (e' w : ℕ∞) + vδ) + 2 * vδ +
          h0 w + ((nlam w * m : ℕ) : ℕ∞) * ((e' w : ℕ∞) * eO) +
          N * ((c0 ℓ (mH w) (jumpsDualTwist (cloudR w (τH w) + lowsR w (τH w))) : ℕ∞) * eO)) + s +
        ∑ e ∈ Finset.Ioo 0 t, Sha e + vhE +
        (t : ℕ∞) * eO * (cB : ℕ∞) * ∑ w ∈ what₂, ((deg w : ℕ∞) + 2) +
        4 * (N + t) * ((cols.card : ℕ∞) + 1) * vδ +
        (t : ℕ∞) * (cols.card : ℕ∞) * H0 + (t : ℕ∞) * ∑ w ∈ qs, IsDiscreteValuationRing.addVal O (ζO w - 1)) ∧
    vδ = eO * ((∑ i ∈ Finset.Ioo 0 t, (s₀ + padicValNat ℓ i) : ℕ) : ℕ∞) ∧
    vδ ≤ eO * ((t * s₀ + padicValNat ℓ t.factorial : ℕ) : ℕ∞)
end Formalism.RepresentationBoundsCohomology.SplitClassesAll


