-- Prove2me | Definitions.hex_69.hex_e1.Def_RPLib_FX_AuxSheaf_003
-- name    : RPLib_FX_AuxSheaf_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:35:37.349843+00:00
-- url     : https://prove2.me/theorems/69e14173-f05c-50aa-b1ed-38268bc30781
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 003
-- statement:
--   File 003 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtLpsi_TensAut`: S4-EtLpsi, part 3: stalks of a tensor product are equivariant
--   * `S4.Def_RP_EtOrth_LineInst`: S4-EtOrth, part 28: the named FOV-LINE instances (a)-(d)
--   * `S4.Def_RP_GOS_C_K4`: S4-GOS-C, part K4: the totally wild consequences (Katz pp.13-14)
--   * `S4.Def_RP_AuxSheaf_Sw`: S4-AuxSheaf L2d (part 1): the composite cover group and breaks along towers
--   * `S4.Def_RP_AuxSheaf_CntR`: S4-AuxSheaf L2f (part 1): breaks at `∞` over a local coefficient ring `Λ`
--   * `S4.Def_RP_AuxSheaf_InL`: S4-AuxSheaf L2e1: inertia at `∞` of a finite cover lifts to the geometric fundamental group
--   * `S4.Def_RP_AuxSheaf_CntX`: S4-AuxSheaf L2f (part 4): `twR` and the cone differential for `ρ ⊗ L_ψ(f)`
--   * `S4.Def_RP_AuxSheaf_Fib`: S4-AuxSheaf, part 1: the fibres of `pr_1^* F ⊗ L_ψ(Fn)` and the stalks of `R^q pr_!` (general `F`)
--   * `S4.Def_RP_EtH2W_WInf`: S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_1b.hex_1f.Def_RPLib_FX_Lisse2D_178

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 003

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtLpsi_TensAut`: S4-EtLpsi, part 3: stalks of a tensor product are equivariant
* `S4.Def_RP_EtOrth_LineInst`: S4-EtOrth, part 28: the named FOV-LINE instances (a)-(d)
* `S4.Def_RP_GOS_C_K4`: S4-GOS-C, part K4: the totally wild consequences (Katz pp.13-14)
* `S4.Def_RP_AuxSheaf_Sw`: S4-AuxSheaf L2d (part 1): the composite cover group and breaks along towers
* `S4.Def_RP_AuxSheaf_CntR`: S4-AuxSheaf L2f (part 1): breaks at `∞` over a local coefficient ring `Λ`
* `S4.Def_RP_AuxSheaf_InL`: S4-AuxSheaf L2e1: inertia at `∞` of a finite cover lifts to the geometric fundamental group
* `S4.Def_RP_AuxSheaf_CntX`: S4-AuxSheaf L2f (part 4): `twR` and the cone differential for `ρ ⊗ L_ψ(f)`
* `S4.Def_RP_AuxSheaf_Fib`: S4-AuxSheaf, part 1: the fibres of `pr_1^* F ⊗ L_ψ(Fn)` and the stalks of `R^q pr_!` (general `F`)
* `S4.Def_RP_EtH2W_WInf`: S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtLpsi_TensAut =====
section

/-!
# S4-EtLpsi, part 3: stalks of a tensor product are equivariant

For points `Φ₁ ⟶ Φ₂` of a site, the induced map of presheaf fibres is compatible with the comultiplication `δ` of the
oplax monoidal fibre functors (**`presheafFiber_δ_natural`**, by germs: `toPresheafFiber_δ`). For etale sheaves
`P`, `Q` and a geometric point `s`, **`tensStalk s P Q : (P ⊗ Q)_s ≅ P_s ⊗ Q_s`** (inverse of the fibre of
`tensPre`, then `δ`) intertwines the action of an automorphism `τ` of `Spec Ω` over `X` with `τ ⊗ τ`
(**`stalkAut_tensStalk`**, `stalkAut_tensStalk_apply`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory GrothendieckTopology Functor

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves

section General

universe w v v' u₁ u'

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  {A : Type u'} [Category.{v'} A] [MonoidalCategory A] [HasColimitsOfSize.{w, w} A]

omit [MonoidalCategory A] in
theorem toPresheafFiber_hom_presheafFiber {Φ₁ Φ₂ : Point.{w} J} (h : Φ₁ ⟶ Φ₂) (U : C) (x : Φ₂.fiber.obj U)
    (P : Cᵒᵖ ⥤ A) :
    Φ₂.toPresheafFiber U x P ≫ h.presheafFiber.app P = Φ₁.toPresheafFiber U (h.hom.app U x) P := by
  rw [Point.Hom.presheafFiber_app, Point.toPresheafFiber_presheafFiberDesc (hφ := _)]

end General

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- **Stalks of a tensor product**, `(P ⊗ Q)_s ≅ P_s ⊗ Q_s`, through the presheaf tensor product. -/
def tensStalk (s : GeomPt X) (P Q : EtSh Λ X) :
    (s.stalkF Λ).obj (P ⊗ Q) ≅ (s.stalkF Λ).obj P ⊗ (s.stalkF Λ).obj Q :=
  (asIso (s.point.presheafFiber.map (tensPre Λ P Q))).symm ≪≫
    asIso (OplaxMonoidal.δ s.point.presheafFiber P.obj Q.obj)

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtOrth_LineInst =====
section

/-!
# S4-EtOrth, part 28: the named FOV-LINE instances (a)-(d)

Over `K` algebraically closed and algebraic over `F_q`, `Λ` finite with `l^m Λ = 0`, `(l : K) ≠ 0`
(LPSI-LIN `lpsiLin` discharges the `LpsiLin` hypothesis):
* **`fovLine_G2`** (a): `H⁰_c(A¹_s, g^* R¹ pr_! L_ψ(T^N + z₁·T + z₂·T^e)) = 0` on `A¹_T × S`, for every line
  `g : A¹_s ⟶ S` over `K` with `g^* z_i = a_i + s·b_i` (`e = 2`, or `3` in characteristic 2);
* **`fovLine_K6`** (b): the same with `L_ψ(...) ⊗ pr_T^* F`, `F` lisse on `A¹` with free closed stalks;
* **`fovLine_K7`** (c): `H⁰_c(A¹_s, R¹ pr_s! (L_ψ(s·T^N) ⊗ pr_T^* F)) = 0`;
* **`fovLine_NFT`** (d): `H⁰_c(A¹_y, R¹ pr_y! (L_ψ(x·y) ⊗ pr_x^* G)) = 0` (`H⁰_c(A¹, NFT G) = 0`);
* `unitSh_closed_basis`: stalks of `Λ_{A¹}` are free of rank one.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtLpsi

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

section Fam

variable {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : A1 K ⟶ S) [LocallyOfFiniteType (g ≫ gS)]
  (hg : g ≫ gS = A1.toSpecK K)

include p hl hΛ hg in
/-- **FOV-LINE (b), K6 lines**: the same for `L_ψ(T^N + z₁·T + z₂·T^e) ⊗ pr_T^* F`, `F` lisse on `A¹` with free
closed stalks. -/
theorem fovLine_K6 (F : EtSh Λ (A1 K)) (hFl : IsLisse Λ F)
    (hF : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj F)))
    (N e : ℕ) (z₁ z₂ : Γ(S, ⊤)) (a₁ b₁ a₂ b₂ : K)
    (h₁ : g.appTop.hom z₁ = γA K[X] (C a₁ + X * C b₁)) (h₂ : g.appTop.hom z₂ = γA K[X] (C a₂ + X * C b₂)) :
    Subsingleton ((A1.cpt K).Hc Λ Set.univ ((pull g Λ).obj ((((A1.cpt K).baseChange gS).Rshriek Λ 1).obj
      (famSh Fq K Λ ψ gS (famFn K gS (X ^ N) X (X ^ e) z₁ z₂) F))) 0) :=
  fovLine_famFn Fq K Λ ψ p l hl m hΛ gS g hg (lpsiLin Fq K Λ ψ l hl m hΛ) F hFl hF _ _ _ z₁ z₂ a₁ b₁ a₂ b₂ h₁ h₂

end Fam

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_GOS_C_K4 =====
section

/-!
# S4-GOS-C, part K4: the totally wild consequences (Katz pp.13-14)

Generic part (any `ρ = τ ∘ π`, geometric group `Γ`, boundary inertia `I_s`):
* `subsingleton_h2c_of_wild`: if a subgroup `W ≤ π(Γ)` has `M_W = 0`, then `H²_c = M_Γ = 0`;
* `bdryInv_eq_bot_of_wild`, `h1cToH1_injective_of_bdryInv`: no inertia invariants at the boundary (e.g. a subgroup
  `W_s ⊆ π(I_s ∩ Γ)` with `M^{W_s} = 0`) makes `H¹_c → H¹` injective;
* `h1cToH1_surjective_of_par`, `h1cEquivH1`: with `H¹_par = H¹` (the local `H¹(I_s ∩ Γ, M)` vanish) it is an iso.
On `𝔸¹` (`K = 𝔽_q(x)`), from `gos_A1`: **`k4_h1c`**: `H²_c = 0` and `Sw_∞ = N dim M` give `h¹_c = (N - 1) dim M`;
**`k4`** bundles the three statements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue Lefschetz

section Gen

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] {M : Type} [AddCommGroup M] [Module k M] {Gf : Type} [Group Gf] (τ : Representation k Gf M) (π : G →* Gf) (Γ : Subgroup G)

theorem subsingleton_of_ker_eq_top {H : Type} [Group H] (ρ' : Representation k H M)
    (h : Coinvariants.ker ρ' = ⊤) : Subsingleton (Coinvariants ρ') := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (Coinvariants.ker ρ') a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (Coinvariants.ker ρ') b
  exact (Submodule.Quotient.eq _).mpr (h ▸ Submodule.mem_top)

/-- Coinvariants under a subgroup of `π(Γ)` surject onto `M_Γ`. -/
theorem coinvKer_eq_top_of_le (W : Subgroup Gf) (hW : W ≤ Γ.map π)
    (hW0 : Coinvariants.ker (τ.comp W.subtype) = ⊤) :
    Coinvariants.ker ((τ.comp π).comp Γ.subtype) = ⊤ := by
  rw [eq_top_iff, ← hW0, Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨⟨w, x⟩, rfl⟩
  obtain ⟨g, hg, hgw⟩ := Subgroup.mem_map.mp (hW w.2)
  have h := Coinvariants.sub_mem_ker (ρ := (τ.comp π).comp Γ.subtype) ⟨g, hg⟩ x
  have he : ((τ.comp π).comp Γ.subtype) ⟨g, hg⟩ = (τ.comp W.subtype) w := by
    simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, hgw]
  rw [he] at h
  exact h

end Gen

theorem k4_alg {h1 dM N : ℕ} {sw : ℚ} (h : (h1 : ℚ) = sw - dM) (hsw : sw = (N : ℚ) * (dM : ℚ)) (hN : 1 ≤ N) :
    h1 = (N - 1) * dM := by
  subst hsw
  have h' : (h1 : ℚ) = (((N - 1) * dM : ℕ) : ℚ) := by
    rw [h, Nat.cast_mul, Nat.cast_sub hN, Nat.cast_one]
    ring
  exact_mod_cast h'

section K4

end K4

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_AuxSheaf_Sw =====
section

/-!
# S4-AuxSheaf L2d (part 1): the composite cover group and breaks along towers

`tower_chiAllBrk` moves "all breaks `x`" of a character along a tower (Herbrand). For `M₁, M₂ ≤ K_U`,
`cmpG` is the joint image of `π₁` in `Gal(M₁) × Gal(M₂)` and `twistP_comp_iotaG` identifies `twistP ρ χ` on
`Gal(M₁ ⊔ M₂)` (through GOS's `iotaG`) with the twist of `ρ ∘ res₁` by `χ ∘ res₂`.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS EtPi1Geo

section Tower

end Tower

section Iota

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] {M1 M2 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) M1] [IsGalois (RatFunc Fq) M1] [FiniteDimensional (RatFunc Fq) M2] [IsGalois (RatFunc Fq) M2] (h1 : M1 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (h2 : M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))

/-- The group of the composite cover: the joint image of `Gal(M₁ ⊔ M₂)` in `Gal(M₁) × Gal(M₂)`. -/
abbrev cmpG : Subgroup ((M1 ≃ₐ[RatFunc Fq] M1) × (M2 ≃ₐ[RatFunc Fq] M2)) :=
  ((resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h1).prod (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h2)).range

end Iota

end RamanujanPetersson.AuxSheaf

end

end

-- ===== S4.Def_RP_AuxSheaf_CntR =====
section

/-!
# S4-AuxSheaf L2f (part 1): breaks at `∞` over a local coefficient ring `Λ`

For the count over a finite local ring `Λ` the representations are `Λ`-linear, not over a field.
* `chiRes χ`: the residue character `G → (Λ/𝔪)ˣ` of `χ : G →* Λ`; if `χ g ≠ 1` forces `χ g - 1` to be a unit
  (`hχu`, true for `p`-th roots of unity with `p` a unit in `Λ`), `chiRes χ` has the kernel of `χ`.
* `upperTriv_sup_left`: if `I^x` acts trivially on a `Λ`-representation `ρ` at every place of `M₁` over `∞`, it does
  on `ρ ∘ res₁` at every place of `M₁ ⊔ M₂` (Herbrand, `Tower.map_upper`).
* `chiUnit_sup_right`: for a nontrivial `Λ`-valued Artin-Schreier character of conductor `N`, `I^v` (`v > N`) is in
  its kernel and some `σ ∈ I^N` at every place of `M₁ ⊔ M₂` over `∞` has `χ σ - 1` a unit.
* `coinvKer_eq_top_of_surj`, `surj_sub_of_unit`: an element `w` with `ρ w - 1` onto kills all coinvariants.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS EtPi1Geo Representation

section Res

variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ] {G : Type} [Group G]

/-- The residue character `G → (Λ/𝔪)ˣ` of `χ : G →* Λ`. -/
def chiRes (χ : G →* Λ) : G →* (IsLocalRing.ResidueField Λ)ˣ :=
  (Units.map (IsLocalRing.residue Λ).toMonoidHom).comp χ.toHomUnits

end Res

section Coinv

variable {k : Type} [CommRing k] {G V : Type} [Group G] [AddCommGroup V] [Module k V]

/-- An element `w` with `ρ w - 1` onto kills the coinvariants of any subgroup containing it. -/
theorem coinvKer_eq_top_of_surj (ρ : Representation k G V) (W : Subgroup G) {w : G} (hw : w ∈ W)
    (hs : ∀ v, ∃ u, ρ w u - u = v) : Coinvariants.ker (ρ.comp W.subtype) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  obtain ⟨u, rfl⟩ := hs v
  exact Coinvariants.sub_mem_ker (ρ := ρ.comp W.subtype) ⟨w, hw⟩ u

/-- Multiplication by `c` with `c - 1` a unit: `u ↦ c • u - u` is onto. -/
theorem surj_sub_of_unit {Λ : Type} [CommRing Λ] [Module Λ V] (f : V → V) {c : Λ} (hc : IsUnit (c - 1))
    (hf : ∀ u, f u = c • u) (v : V) : ∃ u, f u - u = v := by
  refine ⟨(↑(hc.unit⁻¹) : Λ) • v, ?_⟩
  rw [hf, smul_smul, ← sub_smul, ← sub_one_mul, IsUnit.mul_val_inv, one_smul]

end Coinv

section Up

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

end Up

end RamanujanPetersson.AuxSheaf

end

end

-- ===== S4.Def_RP_AuxSheaf_InL =====
section

/-!
# S4-AuxSheaf L2e1: inertia at `∞` of a finite cover lifts to the geometric fundamental group

For a finite Galois `M_f ≤ K_U` over `K = F_q(T)` and a place `Q₀` of `M_f` over `∞`, every element of the inertia
group `I(Q₀) ⊆ Gal(M_f/K)` is `resPt g` for some `g ∈ π₁^geo` (`exists_geo_lift`): lying over a boundary prime of the
pro-chart (`exists_bdry_comap_eq`), inertia lifting at that prime (`exists_inertia_lift`) and `I(Q) ⊆ π₁^geo`
(`inertia_le_geo_S3`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS EtPi1Geo Residue Kummer TameInertia CurveCoh

section InL

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] {Mf : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) Mf] [IsGalois (RatFunc Fq) Mf]

/-- The infinite chart of `M_f` as the integral closure of `R_∞(K)` carries the same `Gal(M_f/K)`-inertia. -/
theorem inertia_map_infEquivM (Q0 : HeightOneSpectrum (Rinf Fq Mf)) {τ : Mf ≃ₐ[RatFunc Fq] Mf}
    (hτ : letI := actRinf Fq (RatFunc Fq) Mf (Mf ≃ₐ[RatFunc Fq] Mf)
      τ ∈ Q0.asIdeal.inertia (Mf ≃ₐ[RatFunc Fq] Mf)) :
    τ ∈ (Q0.asIdeal.map (infEquivM Fq Mf)).inertia (Mf ≃ₐ[RatFunc Fq] Mf) := by
  letI := actRinf Fq (RatFunc Fq) Mf (Mf ≃ₐ[RatFunc Fq] Mf)
  refine AddSubgroup.mem_inertia.2 fun x => ?_
  show τ • x - x ∈ Q0.asIdeal.map (infEquivM Fq Mf)
  have heq : τ • x - x = infEquivM Fq Mf (τ • (infEquivM Fq Mf).symm x - (infEquivM Fq Mf).symm x) :=
    Subtype.ext rfl
  rw [heq]
  exact Ideal.mem_map_of_mem _ (AddSubgroup.mem_inertia.1 hτ _)

end InL

end RamanujanPetersson.AuxSheaf

end

end

-- ===== S4.Def_RP_AuxSheaf_CntX =====
section

/-!
# S4-AuxSheaf L2f (part 4): `twR` and the cone differential for `ρ ⊗ L_ψ(f)`

`twR ρ χ`: `twistP ρ χ` pulled back to `π₁` along `cmpPi`, with `isOpen_ker_twR` and `isEquivariant_twR` (a
`ρ`-equivariant `Λ`-linear map is `twR`-equivariant); `subrep_eq_one` / `quotient_eq_one` (trivial actions pass to
subrepresentations and quotients). **`cx1_surjective_twist`**: the cone differential `d¹` of `twR ρ χ` is onto
(`H2K ≅ H²_c = 0`, `subsingleton_h2c_of_twist`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS EtPi1Geo CurveCoh CP4a PerfectCx Representation EtOrth

section Rep

variable {Λ G W : Type} [CommRing Λ] [Monoid G] [AddCommGroup W] [Module Λ W]

theorem subrep_eq_one (ρ : Representation Λ G W) (A : Submodule Λ W) (hA : ∀ g, A ≤ A.comap (ρ g)) {g : G}
    (h : ρ g = 1) : ρ.subrepresentation A hA g = 1 :=
  LinearMap.ext fun x => Subtype.ext (by
    show ρ g (x : W) = (x : W)
    rw [h]
    rfl)

theorem quotient_eq_one (ρ : Representation Λ G W) (A : Submodule Λ W) (hA : ∀ g, A ≤ A.comap (ρ g)) {g : G}
    (h : ρ g = 1) : ρ.quotient A hA g = 1 :=
  LinearMap.ext fun x => by
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective A x
    show A.mkQ (ρ g w) = A.mkQ w
    rw [h]
    rfl

end Rep

section CntX

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

end CntX

end RamanujanPetersson.AuxSheaf

end

end

-- ===== S4.Def_RP_AuxSheaf_Fib =====
section

/-!
# S4-AuxSheaf, part 1: the fibres of `pr_1^* F ⊗ L_ψ(Fn)` and the stalks of `R^q pr_!` (general `F`)

* `fibPullIso`: `fibSec^* pr_T^* M ≅ M`;
* **`fibFamIsoF`**: `fibSec^* (L_ψ(Fn) ⊗ pr_T^* M) ≅ M ⊗ L_ψ(f)` when `fibSec^* Fn = f`;
* **`auxStalkL`**: at a `K`-rational geometric point `s`, `(R^q pr_! (L_ψ(Fn) ⊗ pr_T^* M))_s ≃ₗ[Λ] H^q_c(A^1_K, M ⊗ L_ψ(f))`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.AuxSheaf

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.Lisse2D

/-- The symmetry `A ⊗ B ≅ B ⊗ A` of etale sheaves (Mathlib's `Sheaf.braidedCategory`). -/
def tensSw {Λ : Type} [CommRing Λ] {Y : Scheme.{0}} (A B : EtSh Λ Y) : A ⊗ B ≅ B ⊗ A :=
  letI := Sheaf.braidedCategory Y.smallEtaleTopology (ModuleCat.{0} Λ)
  β_ A B

end RamanujanPetersson.AuxSheaf

end

end

-- ===== S4.Def_RP_EtH2W_WInf =====
section

/-!
# S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`

* `tInf k`, `jInf k`, `sInf k`: the point `∞` on the `∞`-chart `k[X]` (`X = 1/T`) and the overlap
  `U∞ = Spec k[X] ×_{P¹} A¹` with its two open immersions;
* **`WInf k G`** `:= WildBase (tInf k) (jInf k) ((res (sInf k) Λ).obj G)` (absolute wild inertia at `∞`);
* `WGen k G` (generic-stalk form, along `θ∞ = thetaP1 (chartA1 k) ∞`) and **`wInf_of_wGen`**;
* `WTame k F`: `Pw` acts trivially on the generic stalk of `F`;
* **`hc2_eq_zero_of_wInf`**: `H²_c(A¹, G) = 0` for `G` lisse with `WInf`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k]

/-- `t∞`: the point `∞` on the `∞`-chart `Spec k[X]` (`X = 1/T`). -/
abbrev tInf : A1 k := PushBC.p1Pt k (P1.infPt k)

omit [IsAlgClosed k] in
theorem isClosed_tInf : IsClosed ({tInf k} : Set (A1 k)) :=
  PushBC.isClosed_p1Pt k _ (P1.isClosed_infPt k)

end RamanujanPetersson.EtH2W

end

end


