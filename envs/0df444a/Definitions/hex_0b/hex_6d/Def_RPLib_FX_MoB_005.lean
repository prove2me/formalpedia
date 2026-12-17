-- Prove2me | Definitions.hex_0b.hex_6d.Def_RPLib_FX_MoB_005
-- name    : RPLib_FX_MoB_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:52:49.651772+00:00
-- url     : https://prove2.me/theorems/0b6de65f-ee90-5d9b-b5bd-bfb9ca0bb48e
-- title:
--   Katz's fourth-moment reduction, library file 005
-- statement:
--   File 005 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_LisseDual`: S4-EtSheaves, part 11: lisse sheaves with projective values; Hom and dual
--   * `S4.Def_RP_EtCupB_A4g`: S4-EtCup-B, file 46b: the relative duality A4 as an isomorphism, general tower compactification
--   * `S4.Def_RP_MomentB_Gal`: S4-MomentB, item 6b algebra: the points of `Z` (Katz pp.34-35)
--   * `S4.Def_RP_MomentB_Zst`: S4-MomentB, item 6b geometry: `range iV = Z₁ ∪ Z₂ (∪ Z₀)` (Katz pp.34-35)
--   * `S4.Def_RP_EtPBC_C2_DiagL`: S4-EtPBC-C2, part 14: the diagonal line in `A^(n+1)` and its closure `P¹` (P3-DIM-CURVE for lines)
--   * `S4.Def_RP_MomentB_Pts`: S4-MomentB, item 6b geometry: points of `A⁴` by coordinates; `H^3_c` of the intersections
--   * `S4.Def_RP_MomentB_Sec`: S4-MomentB, item 6b geometry: the planes `Z₁, Z₂` as sections of `A⁴ ⟶ A²`
--   * `S4.Def_RP_MomentB_Pb1`: S4-MomentB, item 6b: the coefficient sheaf `W` pulled back along a map `g : A² ⟶ A⁴`
--   * `S4.Def_RP_MomentB_Pb2`: S4-MomentB, item 6b: `sig_i^* W` is an exterior tensor product on `A² = A¹ ×_K A¹`
--   * `S4.Def_RP_MomentB_Tau`: S4-MomentB, item 6b (B6, characteristic 2): the plane `Z₀ = {(a,a,c,c)}`
--   * `S4.Def_RP_MomentB_Pc0`: S4-MomentB, item 6b (B6, characteristic 2): `sig0^* W` is an exterior tensor product
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_49.hex_85.Def_RPLib_FX_MoA_003
import Definitions.hex_07.hex_90.Def_RPLib_FX_MoA_006
import Definitions.hex_66.hex_eb.Def_RPLib_FX_MoA_008

/-!
# Katz's fourth-moment bound, library file 005

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_LisseDual`: S4-EtSheaves, part 11: lisse sheaves with projective values; Hom and dual
* `S4.Def_RP_EtCupB_A4g`: S4-EtCup-B, file 46b: the relative duality A4 as an isomorphism, general tower compactification
* `S4.Def_RP_MomentB_Gal`: S4-MomentB, item 6b algebra: the points of `Z` (Katz pp.34-35)
* `S4.Def_RP_MomentB_Zst`: S4-MomentB, item 6b geometry: `range iV = Z₁ ∪ Z₂ (∪ Z₀)` (Katz pp.34-35)
* `S4.Def_RP_EtPBC_C2_DiagL`: S4-EtPBC-C2, part 14: the diagonal line in `A^(n+1)` and its closure `P¹` (P3-DIM-CURVE for lines)
* `S4.Def_RP_MomentB_Pts`: S4-MomentB, item 6b geometry: points of `A⁴` by coordinates; `H^3_c` of the intersections
* `S4.Def_RP_MomentB_Sec`: S4-MomentB, item 6b geometry: the planes `Z₁, Z₂` as sections of `A⁴ ⟶ A²`
* `S4.Def_RP_MomentB_Pb1`: S4-MomentB, item 6b: the coefficient sheaf `W` pulled back along a map `g : A² ⟶ A⁴`
* `S4.Def_RP_MomentB_Pb2`: S4-MomentB, item 6b: `sig_i^* W` is an exterior tensor product on `A² = A¹ ×_K A¹`
* `S4.Def_RP_MomentB_Tau`: S4-MomentB, item 6b (B6, characteristic 2): the plane `Z₀ = {(a,a,c,c)}`
* `S4.Def_RP_MomentB_Pc0`: S4-MomentB, item 6b (B6, characteristic 2): `sig0^* W` is an exterior tensor product
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_LisseDual =====
section

/-!
# S4-EtSheaves, part 11: lisse sheaves with projective values; Hom and dual

`IsLisseProj Λ F`: `F` is locally constant with finite projective values (over a local ring such as
`Λ = O/λ^n` these are the lisse sheaves with free values). The class is stable under `f^*`, `⊗`,
`Hom` and the dual (`IsLisseProj.pull/tens/hom/dual`), and the stalk of `F^∨` at every geometric
point is the dual of the stalk of `F` (`IsLisseProj.stalk_dual`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

theorem IsLisseProj.of_iso {F G : EtSh Λ X} (e : F ≅ G) (hF : IsLisseProj Λ F) :
    IsLisseProj Λ G := fun x => by
  obtain ⟨U, v, hv, M, hM, hP, ⟨e'⟩⟩ := hF x
  exact ⟨U, v, hv, M, hM, hP, ⟨(RamanujanPetersson.EtSheaves.pull U.hom Λ).mapIso e.symm ≪≫ e'⟩⟩

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCupB_A4g =====
section

/-!
# S4-EtCup-B, file 46b: the relative duality A4 as an isomorphism, general tower compactification

* `a4Gen`: the adjoint map `R¹f_!G ⟶ Hom(R¹f_!F, T)` of a pairing `e : F ⊗ G ⟶ Λ`; `isIso_a4Gen`;
* **`dualGen`**: the isomorphism `R¹f_!G ≅ Hom(R¹f_!F, T)`;
* `homTwIso`: `Hom(A, Λ(-1)) ≅ A^∨` through the trivialisation `twTrivL` (the geometric form).

Stated over variables `f`, `c`: definitions over the concrete `pullback (A1.toSpecK K) gS` make the kernel compare two spellings of its
`HasPullback` proof at every use.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C3
  RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA
  RamanujanPetersson.EtLpsi

section Tw

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- `Hom(A, Λ(-1)) ≅ A^∨` by the trivialisation of the Tate twist. -/
def homTwIso {S : Scheme.{0}} (A : EtSh Λ S) : homSh A (tw K Λ (l ^ m) S (-1)) ≅ dualSh A :=
  homShCongr (Iso.refl A) (twTrivL K Λ l hl m hΛ S (-1))

end Tw

section Def

end Def

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_MomentB_Gal =====
section

/-!
# S4-MomentB, item 6b algebra: the points of `Z` (Katz pp.34-35)

`Z ⊂ A⁴` is cut out by `x + y = z + w` and `x^e + y^e = z^e + w^e` with `e = 2` (odd
characteristic) or `e = 3` (characteristic 2). Pointwise, in any field:

* `sq_split`: `2 ≠ 0`, `a + b = c + d`, `a² + b² = c² + d²` give `(a = d ∧ b = c) ∨ (a = c ∧ b = d)`
  (`Z = Z₁ ∪ Z₂`);
* `cube_split`: `2 = 0`, `a + b = c + d`, `a³ + b³ = c³ + d³` give
  `(a = d ∧ b = c) ∨ (a = c ∧ b = d) ∨ (a = b ∧ c = d)` (`Z = Z₁ ∪ Z₂ ∪ Z₀`);
* `sq_of_split`, `cube_of_split`: the converses (each piece lies in `Z`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.MomentB

variable {k : Type*} [Field k]

theorem sq_split (h2 : (2 : k) ≠ 0) {a b c d : k} (h1 : a + b = c + d)
    (hq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) : (a = d ∧ b = c) ∨ (a = c ∧ b = d) := by
  have hd : d = a + b - c := by linear_combination (-1 : k) * h1
  subst hd
  have key : 2 * ((c - a) * (c - b)) = 0 := by linear_combination (-1 : k) * hq
  rcases mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left h2) with h | h
  · right; exact ⟨by linear_combination (-1 : k) * h, by linear_combination h⟩
  · left; exact ⟨by linear_combination h, by linear_combination (-1 : k) * h⟩

theorem cube_split (h2 : (2 : k) = 0) {a b c d : k} (h1 : a + b = c + d)
    (hc : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) :
    (a = d ∧ b = c) ∨ (a = c ∧ b = d) ∨ (a = b ∧ c = d) := by
  have hd : d = a + b - c := by linear_combination (-1 : k) * h1
  subst hd
  have key3 : 3 * ((a + b) * ((c - a) * (c - b))) = 0 := by linear_combination (-1 : k) * hc
  have h3 : (3 : k) = 1 := by linear_combination h2
  rw [h3, one_mul] at key3
  rcases mul_eq_zero.1 key3 with h | h
  · right; right
    have hb : b = -a := by linear_combination h
    exact ⟨by linear_combination (-1 : k) * hb + a * h2, by linear_combination c * h2 - h⟩
  · rcases mul_eq_zero.1 h with h' | h'
    · right; left; exact ⟨by linear_combination (-1 : k) * h', by linear_combination h'⟩
    · left; exact ⟨by linear_combination h', by linear_combination (-1 : k) * h'⟩

theorem sq_of_split {a b c d : k} (h : (a = d ∧ b = c) ∨ (a = c ∧ b = d)) :
    a + b = c + d ∧ a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> ring

theorem cube_of_split (h2 : (2 : k) = 0) {a b c d : k}
    (h : (a = d ∧ b = c) ∨ (a = c ∧ b = d) ∨ (a = b ∧ c = d)) :
    a + b = c + d ∧ a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · constructor <;> ring
  · constructor <;> ring
  · constructor
    · linear_combination (a - c) * h2
    · linear_combination (a ^ 3 - c ^ 3) * h2

end RamanujanPetersson.MomentB


end

-- ===== S4.Def_RP_MomentB_Zst =====
section

/-!
# S4-MomentB, item 6b geometry: `range iV = Z₁ ∪ Z₂ (∪ Z₀)` (Katz pp.34-35)

For the closed subscheme `iV : V ⟶ A⁴` of S4-MomentA's `momentIso` (cut out, on closed points, by
`Σ ±T_j = 0` and `Σ ±T_j^e = 0`), with `e = 2` in odd characteristic and `e = 3` in
characteristic 2, the underlying set is the union of the planes
`Z₁ : T₀ = T₃, T₁ = T₂`, `Z₂ : T₀ = T₂, T₁ = T₃` (and `Z₀ : T₀ = T₁, T₂ = T₃` in char 2).

* `crd j`: the `j`-th coordinate ring map `K[X] →+* Γ(A⁴, ⊤)`; `anSum_four`.
* `zset f`: the zero set of a global function (closed); `Zp i j`: the plane `T_i = T_j, T_k = T_l`.
* `range_eq_of`: generic: a closed set with the same points as the zero set of the two sums.
* `range_eq_odd`, `range_eq_two`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial Topology

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi RamanujanPetersson.MomentA

variable (K : Type) [Field K] [IsAlgClosed K]

/-- The coordinate ring maps of `A⁴` (`T₀, …, T₃` in `anSum`'s order). -/
def crd : Fin 4 → (K[X] →+* Γ(An K 4, ⊤))
  | 0 => (An.proj K 3).appTop.hom.comp ((An.proj K 2).appTop.hom.comp
      ((An.proj K 1).appTop.hom.comp ((anFst K 0).appTop.hom.comp (γA K[X]))))
  | 1 => (An.proj K 3).appTop.hom.comp ((An.proj K 2).appTop.hom.comp
      ((anFst K 1).appTop.hom.comp (γA K[X])))
  | 2 => (An.proj K 3).appTop.hom.comp ((anFst K 2).appTop.hom.comp (γA K[X]))
  | 3 => (anFst K 3).appTop.hom.comp (γA K[X])

theorem anSum_four (P : ℕ → K[X]) :
    anSum K P 4 = crd K 0 (P 0) + crd K 1 (P 1) + crd K 2 (P 2) + crd K 3 (P 3) := by
  simp only [anSum, crd, RingHom.comp_apply, map_add, map_zero, add_zero]
  ring

/-- Evaluation of global functions at a point. -/
abbrev ev (x : An K 4) : Γ(An K 4, ⊤) →+* (An K 4).residueField x :=
  ((An K 4).evaluation ⊤ x trivial).hom

/-- The coordinate values at a point. -/
abbrev tv (x : An K 4) (j : Fin 4) : (An K 4).residueField x := ev K x (crd K j X)

theorem ev_sgn (x : An K 4) (e : ℕ) :
    ev K x (anSum K (sgnN K (X ^ e)) 4) =
      tv K x 0 ^ e + tv K x 1 ^ e - (tv K x 2 ^ e + tv K x 3 ^ e) := by
  rw [anSum_four]
  simp only [sgnN, map_add, map_neg, map_pow]
  ring

theorem ev_sgn1 (x : An K 4) :
    ev K x (anSum K (sgnN K X) 4) = tv K x 0 + tv K x 1 - (tv K x 2 + tv K x 3) := by
  have := ev_sgn K x 1
  simp only [pow_one] at this
  exact this

/-- The structure map `K →+* κ(x)`. -/
abbrev kap (x : An K 4) : K →+* (An K 4).residueField x := (ev K x).comp ((crd K 0).comp C)

theorem two_ne_zero_at (h2 : (2 : K) ≠ 0) (x : An K 4) : (2 : (An K 4).residueField x) ≠ 0 := by
  intro h
  apply h2
  apply (kap K x).injective
  rw [map_ofNat, map_zero]
  exact h

theorem two_eq_zero_at (h2 : (2 : K) = 0) (x : An K 4) : (2 : (An K 4).residueField x) = 0 := by
  rw [← map_ofNat (kap K x) 2, h2, map_zero]

/-- The zero set of a global function. -/
def zset (f : Γ(An K 4, ⊤)) : Set (An K 4) := {x | ev K x f = 0}

theorem zset_eq (f : Γ(An K 4, ⊤)) : zset K f = ((An K 4).basicOpen f : Set (An K 4))ᶜ := by
  ext x
  simp only [zset, Set.mem_setOf_eq, Set.mem_compl_iff, SetLike.mem_coe]
  exact Scheme.evaluation_eq_zero_iff_notMem_basicOpen (U := ⊤) _ x trivial f

theorem isClosed_zset (f : Γ(An K 4, ⊤)) : IsClosed (zset K f) := by
  rw [zset_eq]
  exact ((An K 4).basicOpen f).isOpen.isClosed_compl

/-- The plane `T_i = T_j, T_k = T_l`. -/
def Zp (i j k l : Fin 4) : Set (An K 4) :=
  zset K (crd K i X - crd K j X) ∩ zset K (crd K k X - crd K l X)

theorem isClosed_Zp (i j k l : Fin 4) : IsClosed (Zp K i j k l) :=
  (isClosed_zset K _).inter (isClosed_zset K _)

theorem mem_Zp (i j k l : Fin 4) (x : An K 4) :
    x ∈ Zp K i j k l ↔ tv K x i = tv K x j ∧ tv K x k = tv K x l := by
  simp only [Zp, zset, Set.mem_inter_iff, Set.mem_setOf_eq, map_sub, sub_eq_zero]

instance loft_an4 : LocallyOfFiniteType (An.toSpecK K 4) := by
  have h := (EtLeray.anZ_noeth_loft K 4).2
  rw [← (An.cpt K 4).comm]
  infer_instance

instance jacobson_an4 : JacobsonSpace (An K 4) :=
  LocallyOfFiniteType.jacobsonSpace (An.toSpecK K 4)

theorem notMem_basicOpen_of {V : Scheme.{0}} (iV : V ⟶ An K 4) {s : Γ(An K 4, ⊤)}
    (hs : iV.appTop.hom s = 0) (v : V) : iV v ∉ (An K 4).basicOpen s := by
  intro h
  have h' : v ∈ iV ⁻¹ᵁ (An K 4).basicOpen s := h
  rw [Scheme.preimage_basicOpen_top] at h'
  rw [show iV.appTop s = 0 from hs, Scheme.basicOpen_zero] at h'
  exact h'

/-- **Generic set identification**: a closed set `C` whose points are exactly the common zeros of
`s₁, s₂` equals `range iV`. -/
theorem range_eq_of {V : Scheme.{0}} (iV : V ⟶ An K 4) [IsClosedImmersion iV] {s₁ s₂ : Γ(An K 4, ⊤)}
    (hV1 : iV.appTop.hom s₁ = 0) (hV2 : iV.appTop.hom s₂ = 0)
    (hV : ∀ x : An K 4, IsClosed ({x} : Set (An K 4)) → x ∉ Set.range iV →
      x ∈ (An K 4).basicOpen s₁ ∨ x ∈ (An K 4).basicOpen s₂)
    {C : Set (An K 4)} (hC : IsClosed C) (hpt : ∀ x, x ∈ C ↔ (ev K x s₁ = 0 ∧ ev K x s₂ = 0)) :
    Set.range iV = C := by
  have hz : ∀ x s, ev K x s = 0 ↔ x ∉ (An K 4).basicOpen s := fun x s =>
    Scheme.evaluation_eq_zero_iff_notMem_basicOpen (U := ⊤) _ x trivial s
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [hpt, hz, hz]
    exact ⟨notMem_basicOpen_of K iV hV1 v, notMem_basicOpen_of K iV hV2 v⟩
  · have hcl : IsClosed (Set.range iV) := iV.isClosedEmbedding.isClosed_range
    rw [← closure_inter_closedPoints hC]
    refine closure_minimal ?_ hcl
    rintro x ⟨hxC, hxc⟩
    by_contra hx
    rcases hV x hxc hx with h | h
    · exact ((hz x s₁).1 ((hpt x).1 hxC).1) h
    · exact ((hz x s₂).1 ((hpt x).1 hxC).2) h

/-- **Odd characteristic, `e = 2`: `range iV = Z₁ ∪ Z₂`.** -/
theorem range_eq_odd (h2 : (2 : K) ≠ 0) {V : Scheme.{0}} (iV : V ⟶ An K 4) [IsClosedImmersion iV]
    (hV1 : iV.appTop.hom (anSum K (sgnN K X) 4) = 0)
    (hV2 : iV.appTop.hom (anSum K (sgnN K (X ^ 2)) 4) = 0)
    (hV : ∀ x : An K 4, IsClosed ({x} : Set (An K 4)) → x ∉ Set.range iV →
      x ∈ (An K 4).basicOpen (anSum K (sgnN K X) 4) ∨
        x ∈ (An K 4).basicOpen (anSum K (sgnN K (X ^ 2)) 4)) :
    Set.range iV = Zp K 0 3 1 2 ∪ Zp K 0 2 1 3 := by
  refine range_eq_of K iV hV1 hV2 hV ((isClosed_Zp K _ _ _ _).union (isClosed_Zp K _ _ _ _)) ?_
  intro x
  rw [ev_sgn1, ev_sgn, Set.mem_union, mem_Zp, mem_Zp, sub_eq_zero, sub_eq_zero]
  constructor
  · intro h
    exact sq_of_split h
  · rintro ⟨h1, hq⟩
    exact sq_split (two_ne_zero_at K h2 x) h1 hq

/-- **Characteristic 2, `e = 3`: `range iV = Z₀ ∪ (Z₁ ∪ Z₂)`.** -/
theorem range_eq_two (h2 : (2 : K) = 0) {V : Scheme.{0}} (iV : V ⟶ An K 4) [IsClosedImmersion iV]
    (hV1 : iV.appTop.hom (anSum K (sgnN K X) 4) = 0)
    (hV2 : iV.appTop.hom (anSum K (sgnN K (X ^ 3)) 4) = 0)
    (hV : ∀ x : An K 4, IsClosed ({x} : Set (An K 4)) → x ∉ Set.range iV →
      x ∈ (An K 4).basicOpen (anSum K (sgnN K X) 4) ∨
        x ∈ (An K 4).basicOpen (anSum K (sgnN K (X ^ 3)) 4)) :
    Set.range iV = Zp K 0 1 2 3 ∪ (Zp K 0 3 1 2 ∪ Zp K 0 2 1 3) := by
  refine range_eq_of K iV hV1 hV2 hV
    ((isClosed_Zp K _ _ _ _).union ((isClosed_Zp K _ _ _ _).union (isClosed_Zp K _ _ _ _))) ?_
  intro x
  rw [ev_sgn1, ev_sgn, Set.mem_union, Set.mem_union, mem_Zp, mem_Zp, mem_Zp, sub_eq_zero,
    sub_eq_zero]
  have h2x := two_eq_zero_at K h2 x
  constructor
  · rintro (h | h | h)
    · exact cube_of_split h2x (Or.inr (Or.inr h))
    · exact cube_of_split h2x (Or.inl h)
    · exact cube_of_split h2x (Or.inr (Or.inl h))
  · rintro ⟨h1, hc⟩
    rcases cube_split h2x h1 hc with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_EtPBC_C2_DiagL =====
section

/-! # S4-EtPBC-C2, part 14: the diagonal line in `A^(n+1)` and its closure `P¹` (P3-DIM-CURVE for lines)

The diagonal **`diagA K n : A¹ ⟶ A^n`** (the line `x₁ = ⋯ = xₙ` of `A^n`; for `n = 4` the line `L` of
S4-MomentB) and its closure **`diagZ K n : P¹ ⟶ (An.cpt K n).Z`** in `(P¹)^n`, with the square
**`diagA_j`** (`diagA ≫ j = chartA1 ≫ diagZ`) and **`isClosedImmersion_diagZ`** (a section of the first
projection). Hence **`An.hc_add_three_eq_zero_diag`**: `H^(q+3)_c(S, F) = 0` on `A^(n+1)` for every `S` inside the
diagonal line and every `F`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.CurveHn

universe u

section Prod

variable {X₁ X₂ B T T' : Scheme.{u}} {f₁ : X₁ ⟶ B} {f₂ : X₂ ⟶ B} (c₁ : Cpt f₁) (c₂ : Cpt f₂)

/-- A map into the closure of a product compactification, followed by the structure map. -/
theorem prod_lift_i_fbar (a : T ⟶ c₁.Z) (b : T ⟶ c₂.Z) (w : a ≫ c₁.i ≫ c₁.fbar = b ≫ c₂.i ≫ c₂.fbar) :
    (pullback.lift a b w : T ⟶ (c₁.prod c₂).Z) ≫ (c₁.prod c₂).i ≫ (c₁.prod c₂).fbar = b ≫ c₂.i ≫ c₂.fbar := by
  dsimp only [Cpt.prod]
  simp only [pullback.map, pullback.lift_snd_assoc, Category.assoc]

end Prod

variable (K : Type u) [Field K]

/-- The diagonal `A¹ ⟶ A^n` over `K`. -/
def diagA : (n : ℕ) → {g : A1 K ⟶ An K n // g ≫ An.toSpecK K n = A1.toSpecK K}
  | 0 => ⟨A1.toSpecK K, Category.comp_id _⟩
  | n + 1 => ⟨pullback.lift (𝟙 _) (diagA n).1 (by rw [Category.id_comp, (diagA n).2]), by
      change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ An.toSpecK K n = _
      rw [pullback.lift_snd_assoc, (diagA n).2]⟩

/-- The diagonal `P¹ = (A1.cpt K).Z ⟶ (An.cpt K n).Z ⊆ (P¹)^n`: the closure of the diagonal line. -/
def diagZ : (n : ℕ) → {g : (A1.cpt K).Z ⟶ (An.cpt K n).Z //
    g ≫ (An.cpt K n).i ≫ (An.cpt K n).fbar = (A1.cpt K).i ≫ (A1.cpt K).fbar}
  | 0 => ⟨(A1.cpt K).i ≫ (A1.cpt K).fbar, by
      show ((A1.cpt K).i ≫ (A1.cpt K).fbar) ≫ 𝟙 (Spec (CommRingCat.of K)) ≫ 𝟙 (Spec (CommRingCat.of K)) =
        (A1.cpt K).i ≫ (A1.cpt K).fbar
      rw [Category.comp_id, Category.comp_id]⟩
  | n + 1 => ⟨pullback.lift (𝟙 _) (diagZ n).1 (by rw [Category.id_comp, (diagZ n).2]),
      (prod_lift_i_fbar (A1.cpt K) (An.cpt K n) _ _ _).trans (diagZ n).2⟩

/-- The diagonal line `{x₁ = ⋯ = xₙ}` of `A^n`, as a set of points. -/
def diagLine (n : ℕ) : Set (An K n) := Set.range (diagA K n).1

end RamanujanPetersson.EtPBC.C2

end

end

-- ===== S4.Def_RP_MomentB_Pts =====
section

/-!
# S4-MomentB, item 6b geometry: points of `A⁴` by coordinates; `H^3_c` of the intersections

* `cm j : A⁴ ⟶ A¹` (the coordinate maps, `crd_eq`), `an4_hom_ext`, `a1_hom_ext`: morphisms into
  `A⁴` / `A¹` over `K` are determined by their coordinates.
* `appTop_eq_of_ev`: functions with the same value at `x` agree on `Spec κ(x)`;
  `cm_eq_of_tv`: equal coordinate values give equal coordinate maps on `Spec κ(x)`.
* `mem_range_of_lift`: `x ∈ range g` once `Spec κ(x) ⟶ X` factors through `g`.
* `mem_diagLine`: a point with four equal coordinates is on the diagonal line;
  `inter12_sub`, `inter0_sub`: `Z₁ ∩ Z₂` and `Z₀ ∩ (Z₁ ∪ Z₂)` lie on it, so
  `hc3_inter12`, `hc3_inter0`: their `H^3_c` vanish (S4-EtPBC-C2's curve bound).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi RamanujanPetersson.MomentA
  RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtSheaves

variable (K : Type) [Field K] [IsAlgClosed K]

/-- The coordinate maps `A⁴ ⟶ A¹`. -/
def cm : Fin 4 → (An K 4 ⟶ A1 K)
  | 0 => An.proj K 3 ≫ An.proj K 2 ≫ An.proj K 1 ≫ anFst K 0
  | 1 => An.proj K 3 ≫ An.proj K 2 ≫ anFst K 1
  | 2 => An.proj K 3 ≫ anFst K 2
  | 3 => anFst K 3

theorem crd_eq (j : Fin 4) (a : K[X]) : crd K j a = (cm K j).appTop.hom (γA K[X] a) := by
  fin_cases j <;> rfl

theorem cm_toSpecK (j : Fin 4) : cm K j ≫ A1.toSpecK K = An.toSpecK K 4 := by
  have h : ∀ k : ℕ, anFst K k ≫ A1.toSpecK K = An.proj K k ≫ An.toSpecK K k := fun k =>
    pullback.condition
  fin_cases j
  · show An.proj K 3 ≫ An.proj K 2 ≫ An.proj K 1 ≫ anFst K 0 ≫ A1.toSpecK K = _
    rw [h]; rfl
  · show An.proj K 3 ≫ An.proj K 2 ≫ anFst K 1 ≫ A1.toSpecK K = _
    rw [h]; rfl
  · show An.proj K 3 ≫ anFst K 2 ≫ A1.toSpecK K = _
    rw [h]; rfl
  · exact h 3

/-- Morphisms into `A⁴` are determined by the structure map and the coordinates. -/
theorem an4_hom_ext {T : Scheme.{0}} (f g : T ⟶ An K 4)
    (h0 : f ≫ An.toSpecK K 4 = g ≫ An.toSpecK K 4) (hc : ∀ j, f ≫ cm K j = g ≫ cm K j) : f = g := by
  have e : An.toSpecK K 4 = An.proj K 3 ≫ An.proj K 2 ≫ An.proj K 1 ≫ An.proj K 0 ≫ 𝟙 _ := rfl
  rw [e, Category.comp_id] at h0
  refine pullback.hom_ext (hc 3) ?_
  refine pullback.hom_ext ?_ ?_
  · have h := hc 2; simp only [Category.assoc]; exact h
  refine pullback.hom_ext ?_ ?_
  · have h := hc 1; simp only [Category.assoc]; exact h
  refine pullback.hom_ext ?_ ?_
  · have h := hc 0; simp only [Category.assoc]; exact h
  simp only [Category.assoc]; exact h0

theorem diagA_cm (j : Fin 4) : (diagA K 4).1 ≫ cm K j = 𝟙 _ := by
  fin_cases j
  · show pullback.lift (𝟙 _) (diagA K 3).1 _ ≫ An.proj K 3 ≫ An.proj K 2 ≫ An.proj K 1 ≫ anFst K 0 = _
    rw [pullback.lift_snd_assoc]
    show pullback.lift (𝟙 _) (diagA K 2).1 _ ≫ An.proj K 2 ≫ An.proj K 1 ≫ anFst K 0 = _
    rw [pullback.lift_snd_assoc]
    show pullback.lift (𝟙 _) (diagA K 1).1 _ ≫ An.proj K 1 ≫ anFst K 0 = _
    rw [pullback.lift_snd_assoc]
    exact pullback.lift_fst _ _ _
  · show pullback.lift (𝟙 _) (diagA K 3).1 _ ≫ An.proj K 3 ≫ An.proj K 2 ≫ anFst K 1 = _
    rw [pullback.lift_snd_assoc]
    show pullback.lift (𝟙 _) (diagA K 2).1 _ ≫ An.proj K 2 ≫ anFst K 1 = _
    rw [pullback.lift_snd_assoc]
    exact pullback.lift_fst _ _ _
  · show pullback.lift (𝟙 _) (diagA K 3).1 _ ≫ An.proj K 3 ≫ anFst K 2 = _
    rw [pullback.lift_snd_assoc]
    exact pullback.lift_fst _ _ _
  · exact pullback.lift_fst _ _ _

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Sec =====
section

/-!
# S4-MomentB, item 6b geometry: the planes `Z₁, Z₂` as sections of `A⁴ ⟶ A²`

`Z₁ : T₀ = T₃, T₁ = T₂` and `Z₂ : T₀ = T₂, T₁ = T₃` are the images of the sections
`sig1 (a, b) = (a, b, b, a)` and `sig2 (a, b) = (a, b, a, b)` of the projection `A⁴ ⟶ A²` onto
`(T₀, T₁)`; each is a composite of two one-coordinate sections `addC` of `An.proj`.

* `addC`, `addC_proj`, `addC_fst`; `c2` (coordinates of `A²`), `sig1`, `sig2`;
* `sig1_cm`, `sig2_cm` (coordinates), `tv_eq_of_comp`;
* `range_sig1 : range sig1 = Zp 0 3 1 2`, `range_sig2 : range sig2 = Zp 0 2 1 3`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi RamanujanPetersson.MomentA

variable (K : Type) [Field K] [IsAlgClosed K]

/-- The section of `An.proj K n` adding the coordinate `c`. -/
def addC (n : ℕ) (c : An K n ⟶ A1 K) (hc : c ≫ A1.toSpecK K = An.toSpecK K n) :
    An K n ⟶ An K (n + 1) :=
  pullback.lift c (𝟙 _) (by rw [hc, Category.id_comp])

@[reassoc]
theorem addC_proj (n : ℕ) (c : An K n ⟶ A1 K) (hc : c ≫ A1.toSpecK K = An.toSpecK K n) :
    addC K n c hc ≫ An.proj K n = 𝟙 _ :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem addC_fst (n : ℕ) (c : An K n ⟶ A1 K) (hc : c ≫ A1.toSpecK K = An.toSpecK K n) :
    addC K n c hc ≫ anFst K n = c :=
  pullback.lift_fst _ _ _

theorem anFst_toSpecK (n : ℕ) : anFst K n ≫ A1.toSpecK K = An.toSpecK K (n + 1) :=
  pullback.condition

/-- The coordinates of `A²`. -/
def c2 : Fin 2 → (An K 2 ⟶ A1 K)
  | 0 => An.proj K 1 ≫ anFst K 0
  | 1 => anFst K 1

/-- `(a, b) ↦ (a, b, b)`. -/
abbrev s21 : An K 2 ⟶ An K 3 := addC K 2 (anFst K 1) (anFst_toSpecK K 1)

/-- `(a, b) ↦ (a, b, a)`. -/
abbrev s20 : An K 2 ⟶ An K 3 :=
  addC K 2 (An.proj K 1 ≫ anFst K 0) (by rw [Category.assoc, anFst_toSpecK]; rfl)

/-- `(a, b, c) ↦ (a, b, c, a)`. -/
abbrev s30 : An K 3 ⟶ An K 4 :=
  addC K 3 (An.proj K 2 ≫ An.proj K 1 ≫ anFst K 0) (by rw [Category.assoc, Category.assoc, anFst_toSpecK]; rfl)

/-- `(a, b, c) ↦ (a, b, c, b)`. -/
abbrev s31 : An K 3 ⟶ An K 4 :=
  addC K 3 (An.proj K 2 ≫ anFst K 1) (by rw [Category.assoc, anFst_toSpecK]; rfl)

/-- **`sig1 (a, b) = (a, b, b, a)`**, image `Z₁`. -/
abbrev sig1 : An K 2 ⟶ An K 4 := s21 K ≫ s30 K

/-- **`sig2 (a, b) = (a, b, a, b)`**, image `Z₂`. -/
abbrev sig2 : An K 2 ⟶ An K 4 := s20 K ≫ s31 K

theorem sig1_cm : sig1 K ≫ cm K 0 = c2 K 0 ∧ sig1 K ≫ cm K 1 = c2 K 1 ∧
    sig1 K ≫ cm K 2 = c2 K 1 ∧ sig1 K ≫ cm K 3 = c2 K 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [cm, c2, Category.assoc, addC_proj_assoc, addC_fst]

theorem sig2_cm : sig2 K ≫ cm K 0 = c2 K 0 ∧ sig2 K ≫ cm K 1 = c2 K 1 ∧
    sig2 K ≫ cm K 2 = c2 K 0 ∧ sig2 K ≫ cm K 3 = c2 K 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [cm, c2, Category.assoc, addC_proj_assoc, addC_fst]

/-- The projection `A⁴ ⟶ A²` onto `(T₀, T₁)`. -/
abbrev p42 : An K 4 ⟶ An K 2 := An.proj K 3 ≫ An.proj K 2

theorem p42_c2 : p42 K ≫ c2 K 0 = cm K 0 ∧ p42 K ≫ c2 K 1 = cm K 1 := by
  refine ⟨?_, ?_⟩ <;> simp only [p42, c2, cm, Category.assoc]

theorem sig1_p42 : sig1 K ≫ p42 K = 𝟙 _ := by
  simp only [p42, Category.assoc, addC_proj_assoc, addC_proj]

theorem sig2_p42 : sig2 K ≫ p42 K = 𝟙 _ := by
  simp only [p42, Category.assoc, addC_proj_assoc, addC_proj]

theorem toSpecK_p42 : p42 K ≫ An.toSpecK K 2 = An.toSpecK K 4 := rfl

/-- Equal coordinate maps after `g` give equal coordinate values at `g y`. -/
theorem tv_eq_of_comp {Y : Scheme.{0}} (g : Y ⟶ An K 4) (y : Y) {i j : Fin 4}
    (h : g ≫ cm K i = g ≫ cm K j) : tv K (g y) i = tv K (g y) j := by
  apply (g.residueFieldMap y).hom.injective
  change (g.residueFieldMap y).hom ((An K 4).Γevaluation (g y) (crd K i X)) =
    (g.residueFieldMap y).hom ((An K 4).Γevaluation (g y) (crd K j X))
  rw [Scheme.Γevaluation_naturality_apply, Scheme.Γevaluation_naturality_apply, crd_eq, crd_eq]
  change Y.Γevaluation y ((g ≫ cm K i).appTop.hom (γA K[X] X)) =
    Y.Γevaluation y ((g ≫ cm K j).appTop.hom (γA K[X] X))
  rw [h]

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Pb1 =====
section

/-!
# S4-MomentB, item 6b: the coefficient sheaf `W` pulled back along a map `g : A² ⟶ A⁴`

`W = L_ψ(Σ P_j(T_j)) ⊗ ⊗_j T_j^* M_j` (MomentA's `coefW`). If `g` has coordinates `a_j = g ≫ T_j` and
kills `Σ P_j(T_j)`, then `g^* W ≅ a₃^* M₃ ⊗ (a₂^* M₂ ⊗ (a₁^* M₁ ⊗ a₀^* M₀))`.
For `sig1 (a, b) = (a, b, b, a)` and `sig2 (a, b) = (a, b, a, b)` the sum `T₀^N + T₁^N − T₂^N − T₃^N` vanishes.

* `pullAnExtSucc`, `pullAnExt4`, **`pullCoefIso`**;
* `sig1_anSum`, `sig2_anSum`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.MomentA RamanujanPetersson.EtPBC

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ) (P : ℕ → K[X]) (M : ℕ → EtSh Λ (A1 K))

/-- `g^*(T_k^* M_k ⊗ proj^* E_k) ≅ (g ≫ T_k)^* M_k ⊗ (g ≫ proj)^* E_k`. -/
def pullAnExtSucc {Y : Scheme.{0}} (k : ℕ) (g : Y ⟶ An K (k + 1)) :
    (pull g Λ).obj (anExt K Λ M (k + 1)) ≅
      (pull (g ≫ anFst K k) Λ).obj (M k) ⊗ (pull (g ≫ An.proj K k) Λ).obj (anExt K Λ M k) :=
  pullTensIsoGen Λ g _ _ ≪≫
    tensorIso ((C1.pullCompIso' Λ g (anFst K k) _ rfl).app (M k)).symm
      ((C1.pullCompIso' Λ g (An.proj K k) _ rfl).app _).symm

/-- `g^*(⊗_j T_j^* M_j) ≅ a₃^* M₃ ⊗ (a₂^* M₂ ⊗ (a₁^* M₁ ⊗ (a₀^* M₀ ⊗ Λ)))` for `a_j = g ≫ T_j`. -/
def pullAnExt4 {Y : Scheme.{0}} (g : Y ⟶ An K 4) (a : Fin 4 → (Y ⟶ A1 K))
    (ha : ∀ j, g ≫ cm K j = a j) :
    (pull g Λ).obj (anExt K Λ M 4) ≅
      (pull (a 3) Λ).obj (M 3) ⊗ ((pull (a 2) Λ).obj (M 2) ⊗ ((pull (a 1) Λ).obj (M 1) ⊗
        ((pull (a 0) Λ).obj (M 0) ⊗ unitSh Λ Y))) :=
  pullAnExtSucc K Λ M 3 g ≪≫
    tensorIso ((pullCongr Λ (ha 3)).app (M 3))
      (pullAnExtSucc K Λ M 2 _ ≪≫
        tensorIso ((pullCongr Λ (by rw [Category.assoc]; exact ha 2)).app (M 2))
          (pullAnExtSucc K Λ M 1 _ ≪≫
            tensorIso ((pullCongr Λ (by simp only [Category.assoc]; exact ha 1)).app (M 1))
              (pullAnExtSucc K Λ M 0 _ ≪≫
                tensorIso ((pullCongr Λ (by simp only [Category.assoc]; exact ha 0)).app (M 0))
                  (EtMV.pullUnit Λ _).symm)))

theorem appTop_crd {Y : Scheme.{0}} (g : Y ⟶ An K 4) (j : Fin 4) (q : K[X]) :
    g.appTop.hom (crd K j q) = (g ≫ cm K j).appTop.hom (γA K[X] q) := by
  rw [crd_eq, Scheme.Hom.comp_appTop]
  rfl

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Pb2 =====
section

/-!
# S4-MomentB, item 6b: `sig_i^* W` is an exterior tensor product on `A² = A¹ ×_K A¹`

With `T₁ = anFst 1` (the `A¹` factor) and `An.proj 1` (the `A^1 = An K 1` factor):

* **`sig1CoefIso`**: `sig1^* W ≅ (M₂ ⊗ M₁) ⊠ T₀^*(M₃ ⊗ M₀)` (`sig1 (a, b) = (a, b, b, a)`);
* **`sig2CoefIso`**: `sig2^* W ≅ (M₃ ⊗ M₁) ⊠ T₀^*(M₂ ⊗ M₀)` (`sig2 (a, b) = (a, b, a, b)`),

for `W = L_ψ(Σ_j sgn_j T_j^N) ⊗ ⊗_j T_j^* M_j`. For `M = F, F, F^∨, F^∨` both are `(F^∨ ⊗ F) ⊠ T₀^*(F^∨ ⊗ F)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.MomentA RamanujanPetersson.EtPBC

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ) (M : ℕ → EtSh Λ (A1 K))

/-- The coordinates `(a, b, b, a)` of `sig1`. -/
def a1 : Fin 4 → (An K 2 ⟶ A1 K)
  | 0 => c2 K 0
  | 1 => c2 K 1
  | 2 => c2 K 1
  | 3 => c2 K 0

/-- The coordinates `(a, b, a, b)` of `sig2`. -/
def a2 : Fin 4 → (An K 2 ⟶ A1 K)
  | 0 => c2 K 0
  | 1 => c2 K 1
  | 2 => c2 K 0
  | 3 => c2 K 1

theorem sig1_cm' : ∀ j, sig1 K ≫ cm K j = a1 K j := by
  obtain ⟨h0, h1, h2, h3⟩ := sig1_cm K
  intro j
  fin_cases j
  exacts [h0, h1, h2, h3]

theorem sig2_cm' : ∀ j, sig2 K ≫ cm K j = a2 K j := by
  obtain ⟨h0, h1, h2, h3⟩ := sig2_cm K
  intro j
  fin_cases j
  exacts [h0, h1, h2, h3]

/-- `(c2 0)^*(A ⊗ B) ≅ proj^*(T₀^*(A ⊗ B))`. -/
def pullC0Iso (A B : EtSh Λ (A1 K)) :
    (pull (c2 K 0) Λ).obj A ⊗ (pull (c2 K 0) Λ).obj B ≅
      (pull (An.proj K 1) Λ).obj ((pull (anFst K 0) Λ).obj (A ⊗ B)) :=
  (pullTensIsoGen Λ (c2 K 0) A B).symm ≪≫ (C1.pullCompIso' Λ (An.proj K 1) (anFst K 0) (c2 K 0) rfl).app _

/-- `(c2 1)^*A ⊗ (c2 1)^*B ≅ T₁^*(A ⊗ B)`. -/
def pullC1Iso (A B : EtSh Λ (A1 K)) :
    (pull (c2 K 1) Λ).obj A ⊗ (pull (c2 K 1) Λ).obj B ≅ (pull (anFst K 1) Λ).obj (A ⊗ B) :=
  (pullTensIsoGen Λ (c2 K 1) A B).symm ≪≫ (pullCongr Λ (rfl : c2 K 1 = anFst K 1)).app _

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Tau =====
section

/-!
# S4-MomentB, item 6b (B6, characteristic 2): the plane `Z₀ = {(a,a,c,c)}`

`Z₀ = {T₀ = T₁, T₂ = T₃}` is not the image of a section of `p42`; the swap `τ` of the coordinates
`T₁, T₂` of `A⁴` (a `CptIso` of `An.cpt K 4`) carries it to `Z₂ = {T₀ = T₂, T₁ = T₃}`.

* `tau K : CptIso (An.cpt K 4) (An.cpt K 4)`, `tau_cm0` … `tau_cm3`, `tauInv_cm0` … `tauInv_cm3`;
* `mem_Zp_tau`: `τ y ∈ Z₂ ↔ y ∈ Z₀`;
* **`sig0 K := sig2 K ≫ τ⁻¹`** (`(a, a, b, b)`), `sig0_cm`, **`range_sig0 : Set.range (sig0 K) = Zp K 0 1 2 3`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtCompact RamanujanPetersson.MomentA RamanujanPetersson.EtArithA
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi

variable (K : Type) [Field K] [IsAlgClosed K]

section Gen

variable {B X' X0 X Y : Scheme.{0}} {f' : X' ⟶ B} {f0 : X0 ⟶ B} {f : X ⟶ B} {g : Y ⟶ B}
  (c' : Cpt f') (c0 : Cpt f0) (c : Cpt f) (d : Cpt g)

theorem swapP_snd : (cptIsoProd (isoRefl c') (prodSwap12 c0 c d) rfl).eX.hom ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ pb12Hom f0 f g rfl rfl := by
  simp [cptIsoProd, pbIso_hom, prodSwap12, pb12_hom]

theorem swapP_fst : (cptIsoProd (isoRefl c') (prodSwap12 c0 c d) rfl).eX.hom ≫ pullback.fst _ _ =
    pullback.fst _ _ := by
  simp [cptIsoProd, pbIso_hom, isoRefl]

theorem swapP_sf : (cptIsoProd (isoRefl c') (prodSwap12 c0 c d) rfl).eX.hom ≫ pullback.snd _ _ ≫
    pullback.fst _ _ = pullback.snd _ _ ≫ pullback.snd _ _ ≫ pullback.fst _ _ := by
  rw [reassoc_of% (swapP_snd c' c0 c d), pb12Hom_fst]

theorem swapP_ssf : (cptIsoProd (isoRefl c') (prodSwap12 c0 c d) rfl).eX.hom ≫ pullback.snd _ _ ≫
    pullback.snd _ _ ≫ pullback.fst _ _ = pullback.snd _ _ ≫ pullback.fst _ _ := by
  rw [reassoc_of% (swapP_snd c' c0 c d), pb12Hom_snd_fst]

theorem swapP_sss {Z : Scheme.{0}} (q : Y ⟶ Z) : (cptIsoProd (isoRefl c') (prodSwap12 c0 c d) rfl).eX.hom ≫
    pullback.snd _ _ ≫ pullback.snd _ _ ≫ pullback.snd _ _ ≫ q =
      pullback.snd _ _ ≫ pullback.snd _ _ ≫ pullback.snd _ _ ≫ q := by
  rw [reassoc_of% (swapP_snd c' c0 c d), pb12Hom_snd_snd_assoc]

end Gen

/-- **The swap of `T₁` and `T₂`** on `A⁴ = A¹ × (A¹ × (A¹ × A¹))`. -/
def tau : CptIso (An.cpt K 4) (An.cpt K 4) :=
  cptIsoProd (isoRefl (A1.cpt K)) (prodSwap12 (A1.cpt K) (A1.cpt K) (An.cpt K 1)) rfl

omit [IsAlgClosed K] in
theorem tau_cm3 : (tau K).eX.hom ≫ cm K 3 = cm K 3 :=
  swapP_fst (A1.cpt K) (A1.cpt K) (A1.cpt K) (An.cpt K 1)

omit [IsAlgClosed K] in
theorem tau_cm2 : (tau K).eX.hom ≫ cm K 2 = cm K 1 :=
  swapP_sf (A1.cpt K) (A1.cpt K) (A1.cpt K) (An.cpt K 1)

omit [IsAlgClosed K] in
theorem tau_cm1 : (tau K).eX.hom ≫ cm K 1 = cm K 2 :=
  swapP_ssf (A1.cpt K) (A1.cpt K) (A1.cpt K) (An.cpt K 1)

omit [IsAlgClosed K] in
theorem tau_cm0 : (tau K).eX.hom ≫ cm K 0 = cm K 0 :=
  swapP_sss (A1.cpt K) (A1.cpt K) (A1.cpt K) (An.cpt K 1) (anFst K 0)

omit [IsAlgClosed K] in
theorem tauInv_cm (i j : Fin 4) (h : (tau K).eX.hom ≫ cm K j = cm K i) :
    (tau K).eX.inv ≫ cm K i = cm K j := by
  rw [← h, Iso.inv_hom_id_assoc]

/-- `tv` at the image of a point. -/
theorem tv_iff_comp {Y : Scheme.{0}} (g : Y ⟶ An K 4) (y : Y) (i j : Fin 4) :
    tv K (g y) i = tv K (g y) j ↔ Y.Γevaluation y ((g ≫ cm K i).appTop.hom (γA K[X] X)) =
      Y.Γevaluation y ((g ≫ cm K j).appTop.hom (γA K[X] X)) := by
  rw [← (g.residueFieldMap y).hom.injective.eq_iff]
  change (g.residueFieldMap y).hom ((An K 4).Γevaluation (g y) (crd K i X)) =
    (g.residueFieldMap y).hom ((An K 4).Γevaluation (g y) (crd K j X)) ↔ _
  rw [Scheme.Γevaluation_naturality_apply, Scheme.Γevaluation_naturality_apply, crd_eq, crd_eq]
  rfl

/-- **The plane `(a, a, b, b)`**: `sig2 ≫ τ⁻¹`. -/
abbrev sig0 : An K 2 ⟶ An K 4 := sig2 K ≫ (tau K).eX.inv

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Pc0 =====
section

/-!
# S4-MomentB, item 6b (B6, characteristic 2): `sig0^* W` is an exterior tensor product

* `sig0_anSum`: in characteristic 2, `sig0 (a, a, b, b)` kills `Σ_j sgn_j T_j^N`;
* **`sig0CoefIso`**: `sig0^* W ≅ (M₃ ⊗ M₂) ⊠ T₀^*(M₁ ⊗ M₀)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.MomentA RamanujanPetersson.EtPBC

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ) (M : ℕ → EtSh Λ (A1 K))

/-- The coordinates `(a, a, b, b)` of `sig0`. -/
def a0 : Fin 4 → (An K 2 ⟶ A1 K)
  | 0 => c2 K 0
  | 1 => c2 K 0
  | 2 => c2 K 1
  | 3 => c2 K 1

end RamanujanPetersson.MomentB

end

end


