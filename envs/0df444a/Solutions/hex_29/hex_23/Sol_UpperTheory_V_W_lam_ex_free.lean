-- Prove2me | solution 1 for UpperTheory.V.W.lam_ex_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:13:09.487829+00:00
-- url     : https://prove2.me/submissions/5eebf2a3-3f63-4c13-9026-1cff46f560b1

import Definitions.hex_34.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_Inertia
import Definitions.hex_17.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LamZl
import Definitions.hex_b0.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LamFactor
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_ec.hex_05.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantOfOpenSet
import Definitions.hex_0f.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LamFree
import Theorems.hex_0c.hex_2c.Thm_UpperTheory_V_W_exists_character_lifting_psi_free
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_5f.hex_60.Thm_UpperTheory_V_Alg_co_ev
import Theorems.hex_ab.hex_a6.Thm_UpperTheory_V_Alg_co_mvps
import Theorems.hex_4e.hex_4b.Thm_UpperTheory_V_Alg_co_res
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_b2.hex_af.Thm_UpperTheory_V_W_lam_factor
import Theorems.hex_d7.hex_3c.Thm_UpperTheory_V_W_lam_zl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W
private theorem lam_cont {O R R' Γ : Type} [CommRing O] [IsLocalRing O] [CommRing R] [Algebra O R] [IsCO O R]
    [CommRing R'] [Algebra O R'] [IsCO O R'] [TopologicalSpace Γ] (f : R →ₐ[O] R') (x : Γ → R)
    (hx : AdicCont (maximalIdeal R) x) : AdicCont (maximalIdeal R') fun g => f (x g) := fun N => by
  have hle : maximalIdeal R ^ N ≤ (maximalIdeal R' ^ N).comap (f : R →+* R') := by
    refine le_trans (Ideal.pow_right_mono (fun y hy => ?_) N) (Ideal.le_comap_pow _ N)
    show f y ∈ maximalIdeal R'
    rw [← res_eq_zero_iff O, res_map, res_eq_zero_iff]
    exact hy
  exact (hx N).comp (Ideal.quotientMap _ (f : R →+* R') hle)
private theorem lam_res (l : ℕ) [Fact l.Prime] {O R ι : Type} [CommRing O] [IsLocalRing O]
    [CharP (ResidueField O) l] [CommRing R] [Algebra O R] [IsCO O R] [Fintype ι] [DecidableEq ι]
    (χ : Multiplicative (ι → ℤ_[l]) →* Rˣ) (hc : AdicCont (maximalIdeal R) fun x => ((χ x : Rˣ) : R))
    (h1 : ∀ i, res O R (χ (Multiplicative.ofAdd (Pi.single i 1))) = 1) (x) : res O R (χ x) = 1 := by
  haveI := (co_res O).1
  have h := (lam_zl l O (ResidueField O) ι (fun _ => 1) (fun _ => by simp)).unique
    (y₁ := pushCh (res O R : R →+* ResidueField O) χ) (y₂ := 1)
    ⟨lam_cont (res O R) _ hc, fun i => Units.ext (h1 i)⟩
    ⟨fun N => IsLocallyConstant.of_constant _ fun _ _ => rfl, fun i => rfl⟩
  exact congrArg Units.val (DFunLike.congr_fun h x)
private theorem lam_push {l : ℕ} [Fact l.Prime] {F : GFrame l} {O : Type} [CommRing O] [IsLocalRing O]
    [Algebra ℤ_[l] O] {n : ℕ} {r : Resid F O n} {R R' : Type} [CommRing R] [Algebra O R] [IsCO O R]
    [CommRing R'] [Algebra O R'] [IsCO O R'] (f : R →ₐ[O] R') {v : F.Vl} {i : Fin n} {ψ : F.Gv v →* Rˣ}
    (h : r.IsPsi v i ψ) : r.IsPsi v i (pushCh (f : R →+* R') ψ) where
  cont := lam_cont f _ h.cont
  red g := (res_map f _).trans (h.red g)
  mu g := (congrArg f (h.mu g)).trans (f.commutes _)
private theorem lam_fst_cont (l : ℕ) [Fact l.Prime] (d : ℕ) : Continuous (lam_fst l d) :=
  continuous_ofAdd.comp (continuous_fst.comp continuous_toAdd)
private theorem lam_inl_cont (l : ℕ) [Fact l.Prime] (d : ℕ) : Continuous (lam_inl l d) :=
  continuous_ofAdd.comp (continuous_toAdd.prodMk continuous_const)
private theorem lam_inl_fst (l : ℕ) [Fact l.Prime] (d : ℕ) (x : Multiplicative ((Fin d → ℤ_[l]) × ℤ_[l]))
    (hx : x.toAdd.2 = 0) : lam_inl l d (lam_fst l d x) = x := by
  apply Multiplicative.toAdd.injective
  exact Prod.ext rfl hx.symm
private theorem lam_uniq {l : ℕ} [Fact l.Prime] {F : GFrame l} {O : Type} [CommRing O] [IsLocalRing O]
    [Algebra ℤ_[l] O] {n : ℕ} {r : Resid F O n} (L M : LamObj r) :
    ∃ e : L.Λ ≃ₐ[O] M.Λ, ∀ v i g, e ((L.κ v i g : L.Λˣ) : L.Λ) = M.κ v i g := by
  obtain ⟨f, hf, -⟩ := L.univ M.Λ M.κ M.inert
  obtain ⟨g, hg, -⟩ := M.univ L.Λ L.κ L.inert
  refine ⟨AlgEquiv.ofAlgHom f g ((M.univ M.Λ M.κ M.inert).unique (fun v i => ?_) fun v i => rfl)
    ((L.univ L.Λ L.κ L.inert).unique (fun v i => ?_) fun v i => rfl),
    fun v i x => congrArg Units.val (DFunLike.congr_fun (hf v i) x)⟩
  · rw [← hf v i]
    conv_rhs => rw [← hg v i]
    rw [hf v i]
    rfl
  · rw [← hg v i]
    conv_rhs => rw [← hf v i]
    rw [hg v i]
    rfl
end

set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W
namespace UpperTheory.V.W
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (F : GFrame l) (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [Algebra ℤ_[l] O] [Finite (ResidueField O)] [CharP (ResidueField O) l] (n : ℕ) (r : Resid F O n) (d : F.Vl → ℕ) (A : ∀ v, LocAb l (F.Gv v) (F.Iv v) (d v)), Nonempty (LamObj r) ∧ ∀ Λ : LamObj r, ∃ (e : MvPowerSeries (Σ v, Fin n × Fin (d v)) O ≃ₐ[O] Λ.Λ) (ψ₀ : ∀ v, Fin n → F.Gv v →* Oˣ), (∀ v i, r.IsPsi v i (ψ₀ v i)) ∧
      ∀ v i j (g : F.Iv v), (A v).a g = Multiplicative.ofAdd (Pi.single j 1, 0) → ((Λ.κ v i g : Λ.Λˣ) : Λ.Λ) = algebraMap O Λ.Λ (ψ₀ v i g) * (1 + e (MvPowerSeries.X ⟨v, i, j⟩)) := by
  intro l _ F O _ _ _ _ _ _ _ n r d A
  choose ψ₀ hψ₀ using exists_character_lifting_psi_free l F O n r d A
  have hI : ∀ v (g : F.Iv v), ((A v).a g).toAdd.2 = 0 := fun v g => ((A v).inertia _).1 ⟨g, g.2, rfl⟩
  have fac : ∀ (R : Type) [CommRing R] [Algebra O R] [IsCO O R] v i (κ : F.Iv v →* Rˣ),
      (∃ ψ : F.Gv v →* Rˣ, r.IsPsi v i ψ ∧ κ = ψ.comp (F.Iv v).subtype) ↔
      ∃ χ : Multiplicative (Fin (d v) → ℤ_[l]) →* Rˣ,
        AdicCont (maximalIdeal R) (fun x => ((χ x : Rˣ) : R)) ∧ (∀ x, res O R (χ x) = 1) ∧
        κ = (pushCh (Algebra.ofId O R : O →+* R) (ψ₀ v i) * χ.comp ((lam_fst l (d v)).comp (A v).a)).comp
          (F.Iv v).subtype := by
    intro R _ _ _ v i κ
    have hf := lam_factor l F O n r d A R v i _ (lam_push (Algebra.ofId O R) (hψ₀ v i))
    constructor
    · rintro ⟨ψ, hψ, rfl⟩
      obtain ⟨χ, h1, h2, rfl⟩ := (hf ψ).1 hψ
      refine ⟨χ.comp (lam_inl l _), fun N => (h1 N).comp_continuous (lam_inl_cont l _), fun x => h2 _, ?_⟩
      refine MonoidHom.ext fun g => ?_
      show _ * χ ((A v).a g) = _ * χ (lam_inl l _ (lam_fst l _ ((A v).a g)))
      rw [lam_inl_fst l _ _ (hI v g)]
    · rintro ⟨χ, h1, h2, rfl⟩
      exact ⟨_, (hf _).2 ⟨χ.comp (lam_fst l _), fun N => (h1 N).comp_continuous (lam_fst_cont l _),
        fun x => h2 _, rfl⟩, rfl⟩
  let σ : Type := Σ v, Fin n × Fin (d v)
  let P : Type := MvPowerSeries σ O
  haveI : IsCO O P := co_mvps O O σ
  have hX : ∀ s : σ, (MvPowerSeries.X s : P) ∈ maximalIdeal P := fun s h => by
    simpa using MvPowerSeries.isUnit_constantCoeff _ h
  have hu : ∀ s : σ, IsUnit (1 + MvPowerSeries.X s : P) := fun s => by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]; simp
  have hu1 : ∀ s : σ, res O P ((hu s).unit : Pˣ) = 1 := fun s => by
    rw [IsUnit.unit_spec, map_add, map_one, (res_eq_zero_iff O P _).2 (hX s), add_zero]
  choose χ hχ using fun v i => (lam_zl l O P (Fin (d v)) (fun j => (hu ⟨v, i, j⟩).unit) fun j => hu1 _).exists
  have hχ1 : ∀ v i j, ((χ v i (Multiplicative.ofAdd (Pi.single j 1)) : Pˣ) : P) = 1 + MvPowerSeries.X ⟨v, i, j⟩ :=
    fun v i j => congrArg Units.val ((hχ v i).2 j)
  let L : LamObj r :=
    { Λ := P
      κ := fun v i => (pushCh (Algebra.ofId O P : O →+* P) (ψ₀ v i) *
        (χ v i).comp ((lam_fst l (d v)).comp (A v).a)).comp (F.Iv v).subtype
      inert := fun v i => (fac P v i _).2 ⟨χ v i, (hχ v i).1,
        lam_res l _ (hχ v i).1 fun j => by rw [(hχ v i).2 j]; exact hu1 _, rfl⟩
      univ := by
        intro R _ _ _ κ' hκ'
        choose χ' h1 h2 h3 using fun v i => (fac R v i _).1 (hκ' v i)
        have key : ∀ (G : P →ₐ[O] R) v i, pushCh (G : P →+* R) ((pushCh (Algebra.ofId O P : O →+* P) (ψ₀ v i) *
            (χ v i).comp ((lam_fst l (d v)).comp (A v).a)).comp (F.Iv v).subtype) =
            (pushCh (Algebra.ofId O R : O →+* R) (ψ₀ v i) *
            (pushCh (G : P →+* R) (χ v i)).comp ((lam_fst l (d v)).comp (A v).a)).comp (F.Iv v).subtype :=
          fun G v i => by
          ext g
          show G (algebraMap O P _ * _) = algebraMap O R _ * G _
          rw [map_mul, AlgHom.commutes]
          rfl
        obtain ⟨G, ⟨-, hG⟩, hG'⟩ := co_ev O O R σ (Algebra.ofId O R)
          (fun s => (χ' s.1 s.2.1 (Multiplicative.ofAdd (Pi.single s.2.2 1)) : R) - 1) fun s => by
            rw [← res_eq_zero_iff O, map_sub, h2, map_one, sub_self]
        refine ⟨G, fun v i => ?_, fun H hH => hG' H ⟨fun x => H.commutes x, ?_⟩⟩
        · have : pushCh (G : P →+* R) (χ v i) = χ' v i :=
            (lam_zl l O R (Fin (d v)) (fun j => χ' v i (Multiplicative.ofAdd (Pi.single j 1)))
              fun j => h2 v i _).unique ⟨lam_cont G _ (hχ v i).1, fun j => Units.ext (by
                show G ((χ v i _ : Pˣ) : P) = _
                rw [hχ1, map_add, map_one, hG]
                simp)⟩ ⟨h1 v i, fun j => rfl⟩
          rw [key, this, ← h3]
        · rintro ⟨v, i, j⟩
          have h4 := hH v i
          rw [key, h3 v i] at h4
          obtain ⟨g, hgI, hg⟩ := ((A v).inertia (Pi.single j 1, 0)).2 rfl
          have h5 := mul_left_cancel (DFunLike.congr_fun h4 ⟨g, hgI⟩)
          have h6 : H ((χ v i (lam_fst l _ ((A v).a g)) : Pˣ) : P) = χ' v i (lam_fst l _ ((A v).a g)) :=
            congrArg Units.val h5
          have h7 : lam_fst l _ ((A v).a g) = Multiplicative.ofAdd (Pi.single j 1) := by rw [hg]; rfl
          rw [h7, hχ1, map_add, map_one] at h6
          rw [← h6]
          simp }
  refine ⟨⟨L⟩, fun Λ => ?_⟩
  obtain ⟨e, he⟩ := lam_uniq L Λ
  let e' : P ≃ₐ[O] Λ.Λ := e
  refine ⟨e', ψ₀, hψ₀, fun v i j g hg => ?_⟩
  have h7 : lam_fst l _ ((A v).a g) = Multiplicative.ofAdd (Pi.single j 1) := by rw [hg]; rfl
  rw [← he]
  show e' (algebraMap O P (ψ₀ v i g) * ((χ v i (lam_fst l _ ((A v).a g)) : Pˣ) : P)) = _
  rw [h7, hχ1, map_mul, map_add, map_one, AlgEquiv.commutes]
end UpperTheory.V.W
