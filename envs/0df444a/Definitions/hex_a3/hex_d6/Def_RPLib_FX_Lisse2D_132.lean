-- Prove2me | Definitions.hex_a3.hex_d6.Def_RPLib_FX_Lisse2D_132
-- name    : RPLib_FX_Lisse2D_132
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:18:52.787171+00:00
-- url     : https://prove2.me/theorems/a3d6367a-0747-5c78-9de9-620352c7600d
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 132
-- statement:
--   File 132 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CoreA_Pic`: S4-CoreA part Pic (G1a): the Tate module of `Pic⁰(X̄)` is free of rank `2g`
--   * `S4.Def_RP_JacComplete_PicSurj`: The Jacobian (unit S4-JacComplete), part `PicSurj` (L20: `jacPic0` is surjective)
--   * `S4.Def_RP_JacComplete_PicJ`: The Jacobian (unit S4-JacComplete), part `PicJ` (L20, final form)
--   * `S4.Def_RP_JacFrob_Val2`: S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`
--   * `S4.Def_RP_JacFrob_PolyG`: S4-JacFrob, part PolyG: `ℤ[π] → End(J)` on points, generically
--   * `S4.Def_RP_CoreB_Zeta`: Core B, O4: the zeta link
--   * `S4.Def_RP_CupDuality_KumPicDiv`: S4-CurveDuality, O5b (ii): `Pic⁰(X̄)` is `l^n`-divisible for `l ∤ q`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_0e.hex_7c.Def_RPLib_FX_Lisse2D_131

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 132

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CoreA_Pic`: S4-CoreA part Pic (G1a): the Tate module of `Pic⁰(X̄)` is free of rank `2g`
* `S4.Def_RP_JacComplete_PicSurj`: The Jacobian (unit S4-JacComplete), part `PicSurj` (L20: `jacPic0` is surjective)
* `S4.Def_RP_JacComplete_PicJ`: The Jacobian (unit S4-JacComplete), part `PicJ` (L20, final form)
* `S4.Def_RP_JacFrob_Val2`: S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`
* `S4.Def_RP_JacFrob_PolyG`: S4-JacFrob, part PolyG: `ℤ[π] → End(J)` on points, generically
* `S4.Def_RP_CoreB_Zeta`: Core B, O4: the zeta link
* `S4.Def_RP_CupDuality_KumPicDiv`: S4-CurveDuality, O5b (ii): `Pic⁰(X̄)` is `l^n`-divisible for `l ∤ q`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CoreA_Pic =====
section

/-!
# S4-CoreA part Pic (G1a): the Tate module of `Pic⁰(X̄)` is free of rank `2g`

`A = Pic(X̄)[l^∞]` (`AddCommGroup.primaryComponent`, automatically inside `Pic⁰(X̄)`: `primary_le_PicBar0`),
`π = piBar` restricted to it (`piA`). The fixed points of `π ^ m` on `A` are the `l`-primary part of
`Pic⁰(X̄)^(π^m) = Pic⁰(X_m)`, of order `l ^ v_l(h_m)` (`card_fix_piA`, from `card_primaryComponent`).
With `card c = 2g`, `Π c_i = q^g` (`card_eq_two_genus`) and the valuation growth of `h_m = Π (1 - c_i^m)`
(`valuation_growth_padic`), the abstract `tate_rank` gives **`tate_rank_Pic`**: `T_l` of the divisible part of
`A` is free of rank `2g` over `ℤ_[l]`, with the Frobenius matrix `M`, `v det (1 - M^n)` equal to `v_l(h_n)` up to the
bounded contribution of the finite part `Phi = A ⧸ D`, and `Phi = 0 ↔ A` divisible `↔ #A[l] = l ^ 2g`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial Matrix

namespace RamanujanPetersson.CoreA

open Places ZetaSB PicDescent RR

section Pic

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {Ω : Type*} [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable (hk : constField Fq F = ⊥)

section Descent

variable [IsAlgClosed Ω]

/-- **G1a (Core A): `T_l Pic⁰(X̄)` is free of rank `2g`** (`l ≠ char`). `A = Pic(X̄)[l^∞]`, `D = l^k0 A` its divisible
part (`A ⧸ D = Phi` finite), `b1` an `F_l`-basis of `D[l]` with `2g` elements (so `T_l D ≅ ℤ_[l]^(2g)`), `M` the
matrix of `π` on `T_l D`; `v det (1 - M^n) ≤ v_l(h_n) ≤ v det (1 - M^n) + K0`, with equality for all `n` when
`Phi = 0`, and `Phi = 0 ↔ A` is `l`-divisible `↔ #A[l] = l ^ 2g`. -/
theorem tate_rank_Pic (l : ℕ) [hl : Fact l.Prime] (hq : ¬ l ∣ Fintype.card Fq) :
    ∃ (k0 : ℕ) (hdiv : ∀ y : (smulHom (Aℓ Ω hk l) (l ^ k0)).range, ∃ z, l • z = y)
      (b1 : Fin (2 * genusF Fq F) → (smulHom (Aℓ Ω hk l) (l ^ k0)).range) (hb1 : ∀ i, l • b1 i = 0)
      (M : Matrix (Fin (2 * genusF Fq F)) (Fin (2 * genusF Fq F)) ℤ_[l]),
      (∀ d : Fin (2 * genusF Fq F) → ℤ, ∑ i, d i • b1 i = 0 → ∀ i, (l : ℤ) ∣ d i) ∧
      (∀ x : (smulHom (Aℓ Ω hk l) (l ^ k0)).range, l • x = 0 →
        ∃ d : Fin (2 * genusF Fq F) → ℤ, ∑ i, d i • b1 i = x) ∧
      IsTateMat hdiv b1 hb1 (endD (piA Ω hk l) (l ^ k0)) M ∧
      Finite (Aℓ Ω hk l ⧸ (smulHom (Aℓ Ω hk l) (l ^ k0)).range) ∧
      (∃ K0, ∀ n, 0 < n → (1 - M ^ n).det ≠ 0 ∧ (1 - M ^ n).det.valuation ≤ padicValNat l (hBar Ω hk n) ∧
        padicValNat l (hBar Ω hk n) ≤ (1 - M ^ n).det.valuation + K0) ∧
      ((smulHom (Aℓ Ω hk l) (l ^ k0)).range = ⊤ ↔ ∀ y : Aℓ Ω hk l, ∃ z, l • z = y) ∧
      (Nat.card {x : Aℓ Ω hk l // l • x = 0} = l ^ (2 * genusF Fq F) ↔
        (smulHom (Aℓ Ω hk l) (l ^ k0)).range = ⊤) ∧
      ((smulHom (Aℓ Ω hk l) (l ^ k0)).range = ⊤ →
        ∀ n, 0 < n → (1 - M ^ n).det.valuation = padicValNat l (hBar Ω hk n)) := by
  obtain ⟨c, hcard, -, hN, hfin⟩ := classNumber_bar (Ω := Ω) hk
  obtain ⟨hc2g, hprod, L, hL⟩ := card_eq_two_genus hk c hN hcard
  have hh : ∀ N, 0 < N → (hBar Ω hk N : ℂ) = (c.map fun z => 1 - z ^ N).prod := fun N hN0 => by
    have : NeZero N := ⟨hN0.ne'⟩
    obtain ⟨-, h1, h2⟩ := hfin N
    exact h1.trans h2
  have hh0 : ∀ N, 0 < N → hBar Ω hk N ≠ 0 := fun N hN0 => by
    have : NeZero N := ⟨hN0.ne'⟩
    have := (hfin N).1
    exact Nat.card_pos.ne'
  obtain ⟨⟨C₀, hnu⟩, hgrow⟩ :=
    valuation_growth_padic (l := l) hq (genusF Fq F) c hprod L hL (hBar Ω hk) hh hh0
  rw [hc2g] at hnu hgrow
  refine tate_rank (piA Ω hk l) (fun n => padicValNat l (hBar Ω hk n)) C₀ (2 * genusF Fq F) ?_ ?_ ?_ hnu hgrow
  · intro x
    obtain ⟨k, hx⟩ := AddCommGroup.mem_primaryComponent.mp x.2
    exact ⟨k, Subtype.ext (by rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]; exact hx)⟩
  · intro x
    obtain ⟨m, hm, hx⟩ := exists_piBar_iterate_eq hk x.1
    exact ⟨m, hm, Subtype.ext (by rw [piA_iterate_coe]; exact hx)⟩
  · intro m hm
    have : NeZero m := ⟨hm.ne'⟩
    have := (hfin m).1
    exact card_fix_piA hk l m

end Descent

end Pic

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_JacComplete_PicSurj =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicSurj` (L20: `jacPic0` is surjective)

* `phi1 : Sym¹ B → B` (identity on points), `ptSet_phi1`, `liftTuple_phi1`;
* `rangeJ K F`: the image of `jacPic0` in `Pic`; `psiJ_mem_rangeJ`; `psiJ_of_pt` (points `y` of `S_g` with `y u0 ≠ 0`);
* **`jacPic0_surjective`**: for `g ≥ 1` the points `Q + c` (`c` = all but one point of a fixed point of `X0`) give
  `[Q] - [q0] ∈ rangeJ` for all `Q` off the zeros of `f = padMap phi1 c u0`, and `pic0_le_of_gen` finishes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section One

end One

section Surj

variable (K : Type u) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type u) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem psiJ_mem_rangeJ (a : X0 K F) (ha : IsClosed ({a} : Set (X0 K F))) : psiJ K F a ∈ rangeJ K F :=
  ⟨_, jacPic0_lamB K F a ha⟩

open Classical in
set_option maxHeartbeats 400000 in
/-- **L20, surjectivity**: every degree-`0` class is `[σ(D) - D]`. -/
theorem jacPic0_surjective : Function.Surjective (jacPic0 K F) := by
  suffices hle : Pic0K K F ≤ rangeJ K F by
    intro c
    obtain ⟨σ, hσ⟩ := hle (Multiplicative.toAdd c).2
    exact ⟨σ, Multiplicative.toAdd.injective (Subtype.ext hσ)⟩
  rcases Nat.eq_zero_or_pos (genusFK K F) with hg | hg
  · intro c hc
    obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective c
    have hD : D.deg = 0 := by rw [← degPicK_clsK]; exact (mem_Pic0K K F).1 hc
    show clsK K F D ∈ rangeJ K F
    rw [clsK_eq_zero_of_genus_zero hg hD]
    exact (rangeJ K F).zero_mem
  have hd : 1 + (genusFK K F - 1) = genusFK K F := by omega
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (LawRing K F)
  obtain ⟨y0R, -⟩ := exists_algHom_ker_eq (k := K) m
  let y0 := y0R.comp (awayι (K := K) (lawPre K F).u0)
  let t := liftTuple y0
  let c : Fin (genusFK K F - 1) → (Places.Rfin K F →ₐ[K] K) := fun j => t (Fin.cast hd (Fin.natAdd 1 j))
  let q0 := t (Fin.cast hd (Fin.castAdd (genusFK K F - 1) 0))
  let f := padMap (phi1 (k := K) (B := Places.Rfin K F)) c hd (lawPre K F).u0
  have hyQ : ∀ Q : Places.Rfin K F →ₐ[K] K, Q f = padPt phi1 c hd Q (lawPre K F).u0 := fun Q => by
    rw [← comp_padMap]; rfl
  have hq0 : padPt phi1 c hd q0 = y0 := by
    rw [padPt, liftTuple_phi1]
    conv_rhs => rw [← symPt_liftTuple y0]
    congr 1
    funext i
    have hl : (fun _ : Fin 1 => q0) = fun j => t (Fin.cast hd (Fin.castAdd (genusFK K F - 1) j)) := by
      funext j; rw [Fin.fin_one_eq_zero j]
    rw [hl]
    exact (congrFun (Fin.append_castAdd_natAdd (f := fun j => t (Fin.cast hd j))) (Fin.cast hd.symm i)).trans
      (by simp [t])
  have hy0u : y0 (lawPre K F).u0 ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit (lawPre K F).u0).map y0R).ne_zero
  have hq0f : q0 f ≠ 0 := by rw [hyQ, hq0]; exact hy0u
  have hf : f ≠ 0 := fun h => hq0f (by rw [h, map_zero])
  set Θ := ThetaD (lawData K F).Dm3 (lawData K F).Dm2 (lawData K F).c0 (lawData K F).c1
  have hQ : ∀ Q : Places.Rfin K F →ₐ[K] K, Q f ≠ 0 → ∃ a : X0 K F, IsClosed ({a} : Set (X0 K F)) ∧
      psiJ K F a = clsK K F (Zdiv (Finset.univ.image c)) + clsK K F (Finsupp.single (Sum.inl (ptP Q)) 1) -
        clsK K F Θ := by
    intro Q hQf
    obtain ⟨a, ha, hcard, hpsi⟩ := psiJ_of_pt K F (padPt phi1 c hd Q) (by rw [← hyQ]; exact hQf)
    have hpt : ptSet (padPt phi1 c hd Q) = insert Q (Finset.univ.image c) := by
      rw [ptSet_padPt, ptSet_phi1, Finset.insert_eq]
    have hQc : Q ∉ Finset.univ.image c := by
      intro hmem
      rw [hpt, Finset.insert_eq_of_mem hmem] at hcard
      have := Finset.card_image_le (s := Finset.univ) (f := c)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    refine ⟨a, ha, ?_⟩
    rw [hpsi, hpt, Zdiv_insert hQc, clsK_add]
  obtain ⟨a0, ha0, hpsi0⟩ := hQ q0 hq0f
  let S : Finset (Places.Place K F) := (PlacesK.div (incB K F f)).support ∪
    (Set.finite_range (Sum.inr : IsDedekindDomain.HeightOneSpectrum (Places.Rinf K F) → Places.Place K F)).toFinset
  refine pic0_le_of_gen (rangeJ K F) (Sum.inl (ptP q0)) S ?_ ?_
  · intro hmem
    rcases Finset.mem_union.1 hmem with h1 | h1
    · exact (div_incB_ne_zero_iff hf q0).1 (Finsupp.mem_support_iff.1 h1) |> hq0f
    · obtain ⟨P, hP⟩ := (Set.Finite.mem_toFinset _).1 h1
      exact Sum.inr_ne_inl hP
  · intro v hv
    rcases v with P | P
    · obtain ⟨Q, rfl⟩ := exists_ptP P
      have hQf : Q f ≠ 0 := fun h0 => hv (Finset.mem_union_left _
        (Finsupp.mem_support_iff.2 ((div_incB_ne_zero_iff hf Q).2 h0)))
      obtain ⟨a, ha, hpsi⟩ := hQ Q hQf
      have key : clsK K F (Finsupp.single (Sum.inl (ptP Q)) 1) - clsK K F (Finsupp.single (Sum.inl (ptP q0)) 1) =
          psiJ K F a - psiJ K F a0 := by
        rw [hpsi, hpsi0]; abel
      rw [key]
      exact (rangeJ K F).sub_mem (psiJ_mem_rangeJ K F a ha) (psiJ_mem_rangeJ K F a0 ha0)
    · exact (hv (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 (Set.mem_range_self P)))).elim

end Surj

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_PicJ =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicJ` (L20, final form)

**`jacPicEquiv K F : J(K) ≃* Multiplicative Pic⁰(X_K)`** (Milne III.7.5-7.6): `kptEquiv` followed by the bijective
class map `jacPic0` (`jacPic0_injective`, `jacPic0_surjective`).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section PicJ

variable (K : Type u) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type u) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **L20 (Milne III.7.5-7.6)**: `J(K) ≃* Pic⁰(X_K)`, `a ↦ [σ_a(D) - D]`. -/
noncomputable def jacPicEquiv : (𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) ≃* Multiplicative (Pic0K K F) :=
  (kptEquiv K F).trans (MulEquiv.ofBijective (jacPic0 K F) ⟨jacPic0_injective K F, jacPic0_surjective K F⟩)

end PicJ

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacFrob_Val2 =====
section

/-!
# S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`

Generic:
* `ptOf_comp_xMap`, `symPt_comp_symMap`, `ptSet_comp_symMap`: the support of `y ∘ symMap f` is `(supp y) ∘ f`;
* `thetaK`, `psiJ_kpt`: `psiJ (kpt y) = [Z(y|S_g)] - [Θ]`; `cls_of_kpt`, `cls_mor`, `cls_mor_hom`: classes of `a` and `a ≫ mor φ hφ`.

For `J = J_{F-bar}` over `k-bar`:
* `PhiR_eq_pow`: `Φ b = (σ⁻¹ b)^q` on `Rfin`; `ptP_comp_PhiR`: the place of `χ ∘ Φ` is `σ_*` of the place of `χ`;
* `comp_PhiR_injective`, `Zdiv_image_PhiR`, `Zdiv_ptSet_PhiS`: `Z(y ∘ Φ_S) = σ_* Z(y)`;
* `cTheta = σ_*[Θ] - [Θ] ∈ Pic⁰`; **`jacPicEquiv_piJ0`**: `[a ≫ π_J⁰] = σ_*[a] + cTheta`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory IsDedekindDomain
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR
open RamanujanPetersson.PicDescent

universe u

section SymPt

end SymPt

section Gen

end Gen

section Spec

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : Places.constField Fq F = ⊥)

set_option synthInstance.maxHeartbeats 100000 in
theorem cTheta_mem_Pic0K : cTheta Fq F Ω hk ∈ Pic0K (kbar Fq Ω) (Fbar Fq F Ω) := by
  rw [mem_Pic0K, cTheta, map_sub, degPicK_sigPic, sub_self]

end Spec

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_PolyG =====
section

/-!
# S4-JacFrob, part PolyG: `ℤ[π] → End(J)` on points, generically

For a map `ψ : J ⟶ J` whose action on the classes of the `K`-points is `πM` (through an additive map `t`
from `Pic⁰`): `cls_piter`, **`cls_polyEnd`** (`F(ψ)` acts as `aeval πM F`), `hom_ext_kpt` (maps `J ⟶ J` agreeing
on `K`-points are equal), `polyEnd_X`, **`polyEnd_mul_of_cls`** (`F G ↦ (FG)(ψ) = G(ψ) ≫ F(ψ)`: the ring map
`ℤ[π] → End(J)`), `polyEnd_eq_one_iff`, **`kerPtsEquiv`** (`Ker F(ψ)(K) ≃ ker (aeval πM F)`),
**`degree_polyEnd_eq_card_ker`** (`deg F(ψ) = #ker (aeval πM F)` when `dψ = 1`, `p ∤ F(0)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Gen

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable {M : Type*} [AddCommGroup M]

/-- Maps `J ⟶ J` that agree on all `K`-points are equal. -/
theorem hom_ext_kpt (φ ψ : Jac K F ⟶ Jac K F)
    (h : ∀ a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F, a ≫ φ = a ≫ ψ) : φ = ψ := by
  have : LocallyOfFiniteType (Jac K F).hom := inferInstance
  refine eq_of_kpt_eq (U := ⊤) (by rw [TopologicalSpace.Opens.coe_top]; exact dense_univ) φ ψ fun u => ?_
  rw [← Category.assoc, ← Category.assoc]
  exact h _

end Gen

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_CoreB_Zeta =====
section

/-!
# Core B, O4: the zeta link

* `multiset_eq_of_powerSum_le`: `#c ≤ #ω`, `0 ∉ ω` and equal power sums force `c = ω`.
* `coe_piBar0_pow`, `card_ker_one_sub_X_pow_piBar0`: `ker (1 - π^m) = Pic⁰(X̄)^(π^m)`.
* `piBar0_injective`: the Frobenius is injective on `Pic⁰(X̄)`.
* `zeta_link D`: for degree data `D` on `ℤ[π]`, `gD = g` and `χ_D = P0` with `P0 ∈ ℤ[X]` the zeta polynomial
  `Π (X - ω_i)` (for any `c` with `#c ≤ 2g` and the point-count formula).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CoreB

open RamanujanPetersson.JacAlg RamanujanPetersson.JacComplete RamanujanPetersson.JacFrob RamanujanPetersson.RR
open RamanujanPetersson.PicDescent RamanujanPetersson.Places

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

/-- **O4.** Degree data on `ℤ[π]` has genus `g` and characteristic polynomial the integral zeta polynomial. -/
theorem zeta_link {gD : ℕ} (D : DegreeData (piBar0 Fq F Ω hk) gD (ringChar Fq)) :
    gD = genusF Fq F ∧ ∀ c : Multiset ℂ, Multiset.card c ≤ 2 * genusF Fq F →
      (∀ m : ℕ, 1 ≤ m → (numPoints Fq F m : ℂ) = 1 + (Fintype.card Fq : ℂ) ^ m - (c.map (· ^ m)).sum) →
      ∃ P0 : ℤ[X], P0.map (Int.castRingHom ℂ) = (c.map fun r => X - C r).prod ∧
        D.charPoly = P0.map (Int.castRingHom ℚ) := by
  obtain ⟨ω, hcard, hnorm, -, hN, h0, -, -, P0, -, hP0⟩ := CP4a.zeta_RH_FE hk
  have hU : ∀ c : Multiset ℂ, Multiset.card c ≤ 2 * genusF Fq F →
      (∀ m : ℕ, 1 ≤ m → (numPoints Fq F m : ℂ) = 1 + (Fintype.card Fq : ℂ) ^ m - (c.map (· ^ m)).sum) →
      c = ω := fun c hc hcN => multiset_eq_of_powerSum_le (hcard ▸ hc) h0 fun m hm =>
    sub_right_injective ((hcN m hm).symm.trans (hN m hm))
  obtain ⟨c', hc', -, hc'N, hc'h⟩ := classNumber_bar (Ω := Ω) hk
  have hcω := hU c' hc' hc'N
  have hp : ringChar Fq ≠ 1 := CharP.ringChar_ne_one
  have hdeg : ∀ m : ℕ, 1 ≤ m → (D.deg (1 - X ^ m) : ℂ) = (ω.map fun w => 1 - w ^ m).prod := fun m hm => by
    have : NeZero m := ⟨by omega⟩
    obtain ⟨-, h1, h2⟩ := hc'h m
    rw [D.card_ker_one_sub_X_pow hp m hm, card_ker_one_sub_X_pow_piBar0, h1, h2, hcω]
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hprod := D.charPoly_map_eq_prod (piBar0_injective Fq F Ω hk) hq ω hnorm hdeg
  have hmap : D.charPoly = P0.map (Int.castRingHom ℚ) := by
    refine Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective ?_
    rw [hprod, Polynomial.map_map, ← hP0]
    congr 1
  refine ⟨?_, fun c hc hcN => ⟨P0, by rw [hU c hc hcN]; exact hP0, hmap⟩⟩
  have h2 := congrArg Polynomial.natDegree hprod
  rw [Polynomial.natDegree_map, D.charPoly_natDegree, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card,
    hcard] at h2
  omega

end RamanujanPetersson.CoreB


end

-- ===== S4.Def_RP_CupDuality_KumPicDiv =====
section

/-!
# S4-CurveDuality, O5b (ii): `Pic⁰(X̄)` is `l^n`-divisible for `l ∤ q`

CB1 (`CoreB.divisible_Aℓ`) divides only the `l`-primary part. Here:
* `exists_pow_smul_of_torsion` (generic): in an abelian group whose `l`-primary part is `l`-divisible, a torsion element
  of a subgroup `H ⊇ G[l^∞]` is `l^n`-divisible inside `H`;
* `ofBar_mem_fixedBar`, **`torsion_PicBar0`**: `Pic⁰(X̄)` is torsion (each class lies in the finite `Pic⁰(X̄)^(π^m)`);
* **`pic0Bar_divisible`**, **`pic0K_divisible`**: every class of `Pic⁰(X̄)`, resp. of `Pic⁰(F̄ / k̄)`, is `l^n`-divisible.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.CupDuality

open RamanujanPetersson.JacAlg RamanujanPetersson.JacComplete RamanujanPetersson.JacFrob RamanujanPetersson.RR
open RamanujanPetersson.PicDescent RamanujanPetersson.Places RamanujanPetersson.CoreA

section Gen

end Gen

section Pic

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

/-- **`Pic⁰(X̄)` is torsion.** -/
theorem torsion_PicBar0 (x : PicBar Ω hk) (hx : x ∈ PicBar0 Ω hk) : ∃ m : ℕ, 0 < m ∧ m • x = 0 := by
  revert hx
  refine AddCommGroup.DirectLimit.induction_on x fun j y => ?_
  intro hx
  obtain ⟨c, -, -, -, h4⟩ := classNumber_bar (Ω := Ω) hk
  have := (h4 (lev j)).1
  have hmem : ofBar Ω hk j y ∈ (fixedBar Ω hk (lev j) ⊓ PicBar0 Ω hk : AddSubgroup (PicBar Ω hk)) :=
    AddSubgroup.mem_inf.2 ⟨ofBar_mem_fixedBar Fq F Ω hk j y, hx⟩
  refine ⟨Nat.card (fixedBar Ω hk (lev j) ⊓ PicBar0 Ω hk : AddSubgroup (PicBar Ω hk)), Nat.card_pos, ?_⟩
  have h0 := card_nsmul_eq_zero'
    (x := (⟨_, hmem⟩ : (fixedBar Ω hk (lev j) ⊓ PicBar0 Ω hk : AddSubgroup (PicBar Ω hk))))
  have h1 := congrArg (AddSubgroup.subtype (fixedBar Ω hk (lev j) ⊓ PicBar0 Ω hk)) h0
  rw [map_nsmul, map_zero] at h1
  exact h1

end Pic

end RamanujanPetersson.CupDuality


end


