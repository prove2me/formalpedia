-- Prove2me | Definitions.hex_72.hex_82.Def_RPLib_FX_MoB_008
-- name    : RPLib_FX_MoB_008
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:36:28.877602+00:00
-- url     : https://prove2.me/theorems/72828e81-a91a-5810-bf99-73a038309713
-- title:
--   Katz's fourth-moment reduction, library file 008
-- statement:
--   File 008 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentB_Top1`: S4-MomentB, top-corner Leray, part 1: row `1` at the top corner
--   * `S4.Def_RP_MomentB_Top2`: S4-MomentB, top-corner Leray, part 2: every row
--   * `S4.Def_RP_MomentB_Top3`: S4-MomentB, top-corner Leray, part 3: étale sheaves
--   * `S4.Def_RP_MomentB_Tns`: S4-MomentB, item 6b algebra: orders of tensor products
--   * `S4.Def_RP_MomentB_Tb`: S4-MomentB, item 6b (B5): counting `H²_c ⊗ H²_c`
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_e8.hex_cd.Def_RPLib_FX_EtLerayHcL_001

/-!
# Katz's fourth-moment bound, library file 008

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentB_Top1`: S4-MomentB, top-corner Leray, part 1: row `1` at the top corner
* `S4.Def_RP_MomentB_Top2`: S4-MomentB, top-corner Leray, part 2: every row
* `S4.Def_RP_MomentB_Top3`: S4-MomentB, top-corner Leray, part 3: étale sheaves
* `S4.Def_RP_MomentB_Tns`: S4-MomentB, item 6b algebra: orders of tensor products
* `S4.Def_RP_MomentB_Tb`: S4-MomentB, item 6b (B5): counting `H²_c ⊗ H²_c`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentB_Top1 =====
section

/-!
# S4-MomentB, top-corner Leray, part 1: row `1` at the top corner

`adj : L ⊣ R`, `L` exact, enough injectives. If `R^(q+2) N = 0` for all `q` and `Ext^k(A, M) = 0` for every
`M` and every `k > m`, then **`row1Top`**: `Ext^m(A, R¹ N) ≃+ Ext^(m+1)(L A, N)`.
Same proof as `row1Equiv` (EtLeray GS1), with the vanishing `Ext^(m+1)(A, -) = 0` in place of the
injectivity of `R N`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtLeray

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasExt.{w} C] [HasExt.{w} D]
variable {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
variable [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] [R.Additive]
variable [PreservesFiniteLimits R] [EnoughInjectives C]
variable (A : D) {N : C} (P : InjectiveResolution N) (m : ℕ)
variable (hA : ∀ (M : D) (k : ℕ), m < k → ∀ e : Ext.{w} A M k, e = 0)

include hA in
theorem beta1_surjective_top : Function.Surjective (beta1 A P (R := R) m) := by
  intro z
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ A (baseSC_shortExact P R) z rfl
    (hA _ (m + 1) (by omega) _)
  exact ⟨x, hx⟩

variable (hN : ∀ q : ℕ, IsZero ((R.rightDerived (q + 2)).obj N))

attribute [local instance] Ext.subsingleton_of_injective

include hA hN in
theorem ker_beta1_eq_top : (beta1 A P (R := R) m).ker = (phi1 adj A P m).ker := by
  have hP0 : ∀ q : ℕ, IsZero ((R.rightDerived (q + 1)).obj (P.cocomplex.X 0)) :=
    fun q => R.isZero_rightDerived_obj_injective_succ q _
  ext x
  simp only [AddMonoidHom.mem_ker, beta1_apply, phi1_apply]
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₂ A (baseSC_shortExact P R) x hx
    obtain ⟨z, rfl⟩ := Ext.covariant_sequence_exact₃ A (imSC_shortExact P R) y rfl
      (hA _ (m + 1) (by omega) _)
    have e1 : (z.comp (Ext.mk₀ (Abelian.factorThruImage (Rπ P R))) (add_zero m)).comp
        (Ext.mk₀ (Abelian.image.ι (Rπ P R))) (add_zero m) = z.comp (Ext.mk₀ (R.map (cokernel.π (P.ι.f 0))))
          (add_zero m) := by
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Abelian.image.fac]
    change (edge adj A (Qc P) m ((z.comp (Ext.mk₀ (Abelian.factorThruImage (Rπ P R))) (add_zero m)).comp
        (Ext.mk₀ (Abelian.image.ι (Rπ P R))) (add_zero m))).comp (presQ_shortExact P).extClass rfl = 0
    rw [e1, edge_comp_mk₀, Ext.comp_assoc _ _ _ (add_zero m) (zero_add 1) (by omega),
      (presQ_shortExact P).comp_extClass, Ext.comp_zero]
  · intro hx
    obtain ⟨w, hw⟩ := Ext.covariant_sequence_exact₃ (L.obj A) (presQ_shortExact P) _ rfl hx
    obtain ⟨z, rfl⟩ := (edge_bijective adj A m _ hP0).2 w
    have hx' : x = z.comp (Ext.mk₀ (R.map (cokernel.π (P.ι.f 0)))) (add_zero m) := by
      apply (edge_bijective adj A m (Qc P) (qc_acyclic P hN)).1
      rw [edge_comp_mk₀]
      exact hw.symm
    rw [hx', Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    change z.comp (Ext.mk₀ (Rπ P R ≫ cokernel.π (Rπ P R))) (add_zero m) = 0
    rw [cokernel.condition, Ext.mk₀_zero, Ext.comp_zero]

include hA hN in
/-- **Row `1` at the top corner**: `Ext^m(A, R¹ N) ≃+ Ext^(m+1)(L A, N)` when `R^(q+2) N = 0` for all `q`
and `Ext^k(A, -) = 0` for `k > m`. -/
def row1Top : Ext A ((R.rightDerived 1).obj N) m ≃+ Ext (L.obj A) N (m + 1) :=
  (extIsoR A (r1Iso P R) m).trans
    ((QuotientAddGroup.quotientKerEquivOfSurjective _ (beta1_surjective_top A P m hA)).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq (ker_beta1_eq_top adj A P m hA hN)).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective _ (phi1_surjective adj A P hN m))))

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Top2 =====
section

/-!
# S4-MomentB, top-corner Leray, part 2: every row

`adj : L ⊣ R`, `L` exact, enough injectives. **`topEquiv`** (top corner of the Leray spectral sequence):
if `R^q N = 0` for all `q > Q` and `Ext^k(A, M) = 0` for every `M` and every `k > m`, then
`Ext^m(A, R^Q N) ≃+ Ext^(m+Q)(L A, N)`.
Rows `0`, `1` are `edgeEquiv`, `row1Top`; rows `j + 2` by dimension shift along `N ↪ P⁰ ↠ Qc P`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtLeray

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasExt.{w} C] [HasExt.{w} D]
variable {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
variable [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] [R.Additive]
variable [PreservesFiniteLimits R] [EnoughInjectives C]
variable (A : D) (m : ℕ) (hA : ∀ (M : D) (k : ℕ), m < k → ∀ e : Ext.{w} A M k, e = 0)

theorem qc_top {N : C} (P : InjectiveResolution N) (j : ℕ)
    (hN : ∀ q : ℕ, j + 2 < q → IsZero ((R.rightDerived q).obj N)) :
    ∀ q : ℕ, j + 1 < q → IsZero ((R.rightDerived q).obj (Qc P)) := by
  intro q hq
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  exact (hN (q' + 2) (by omega)).of_iso (dsIso P R q')

include hA in
/-- **Top-corner Leray**: `R^q N = 0` for `q > Q` and `Ext^(>m)(A, -) = 0` ⇒
`Ext^m(A, R^Q N) ≃+ Ext^(m+Q)(L A, N)`. -/
def topEquiv : (Q : ℕ) → (N : C) → (∀ q : ℕ, Q < q → IsZero ((R.rightDerived q).obj N)) →
    Ext A ((R.rightDerived Q).obj N) m ≃+ Ext (L.obj A) N (m + Q)
  | 0, N, hN =>
    (extIsoR A (R.rightDerivedZeroIsoSelf.app N) m).trans
      (edgeEquiv adj A N (fun q => hN (q + 1) (by omega)) m)
  | 1, N, hN =>
    row1Top adj A (injectiveResolution N) m hA (fun q => hN (q + 2) (by omega))
  | j + 2, N, hN =>
    (extIsoR A (dsIso (injectiveResolution N) R j).symm m).trans
      ((topEquiv (j + 1) (Qc (injectiveResolution N)) (qc_top (injectiveResolution N) j hN)).trans
        (deltaEquiv (L.obj A) (injectiveResolution N) (m + j) (m + (j + 2)) (by omega)))

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Top3 =====
section

/-!
# S4-MomentB, top-corner Leray, part 3: étale sheaves

For `h : X ⟶ Y` and an étale sheaf `N` on `X`: if `R^q h_* N = 0` for all `q > Q` and
`H^k(Y, M) = 0` for every sheaf `M` on `Y` and every `k > m`, then
**`topPushEquiv`**: `H^m(Y, R^Q h_* N) ≃+ H^(m+Q)(X, N)`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]

/-- **Top-corner Leray for `h_*`**: `R^q h_* N = 0` for `q > Q` and `H^(>m)(Y, -) = 0` ⇒
`H^m(Y, R^Q h_* N) ≃+ H^(m+Q)(X, N)`. -/
def topPushEquiv {X Y : Scheme.{u}} (h : X ⟶ Y) (m : ℕ)
    (hY : ∀ (M : EtSh Λ Y) (k : ℕ), m < k → ∀ e : H Λ M k, e = 0) (Q : ℕ) (N : EtSh Λ X)
    (hN : ∀ q : ℕ, Q < q → IsZero (((push h Λ).rightDerived q).obj N)) :
    H Λ (((push h Λ).rightDerived Q).obj N) m ≃+ H Λ N (m + Q) :=
  haveI : PreservesLimitsOfSize (push h Λ) := (pullAdj h Λ).rightAdjoint_preservesLimits
  haveI : PreservesFiniteLimits (push h Λ) := inferInstance
  (topEquiv (pullAdj h Λ) (unitSh Λ Y) m hY Q N hN).trans
    (extIsoLeft (EtMV.pullUnit Λ h) N (m + Q))

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Tns =====
section

/-!
# S4-MomentB, item 6b algebra: orders of tensor products

The excision bound for `H^4_c(Z_i)` (Katz p.35, Kunneth) is a tensor product
`H^2_c(End F) ⊗ H^2_c(End F)`; over `Λ = O/λ^n` it has order about `|Λ|` (not `|Λ|^2`) because
`H^2_c(End F) ≅ Λ ⊕ A'` with `A'` of bounded order (the trace splits off `Λ`).

* `card_tensor_le`: `|M ⊗ N| ≤ |M| ^ |N|` (crude, for the bounded torsion parts).
* `card_tensor_le_mu`: `|M ⊗ N| ≤ |M| ^ g` when `N` is spanned by `g` elements.
* `splitOfSurj`: a surjection `f : A → R` splits, `A ≃ ker f × R`.
* `card_tensor_split_le`: for surjections `fA : A → R`, `fB : B → R`,
  `|A ⊗ B| ≤ |R| · |ker fB| · |ker fA| · |ker fA| ^ |ker fB|`.
-/

set_option autoImplicit false

open TensorProduct

noncomputable section

namespace RamanujanPetersson.MomentB

variable {R : Type*} [CommRing R]

/-- `|M ⊗ N| ≤ |M| ^ g` when `N` is spanned by the family `v : Fin g → N`. -/
theorem card_tensor_le_mu (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Finite M] {g : ℕ} (v : Fin g → N) (hv : Submodule.span R (Set.range v) = ⊤) :
    Nat.card (M ⊗[R] N) ≤ Nat.card M ^ g := by
  let L : (Fin g → M) →ₗ[R] M ⊗[R] N :=
    ∑ i : Fin g, ((TensorProduct.mk R M N).flip (v i)).comp (LinearMap.proj i)
  have hL : ∀ f, L f = ∑ i, f i ⊗ₜ[R] v i := by
    intro f
    simp [L, LinearMap.sum_apply]
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
    rintro _ ⟨m, n, rfl⟩
    have hn : n ∈ Submodule.span R (Set.range v) := hv ▸ Submodule.mem_top
    induction hn using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨Pi.single i m, ?_⟩
      rw [hL]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_apply, hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb, TensorProduct.tmul_add]⟩
    | smul r x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨r • a, by rw [map_smul, ha, TensorProduct.tmul_smul]⟩
  calc Nat.card (M ⊗[R] N) ≤ Nat.card (Fin g → M) := Nat.card_le_card_of_surjective L hsurj
    _ = Nat.card M ^ g := by simp [Nat.card_fun]

/-- `|M ⊗ N| ≤ |M| ^ |N|`. -/
theorem card_tensor_le (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Finite M] [Finite N] : Nat.card (M ⊗[R] N) ≤ Nat.card M ^ Nat.card N := by
  have := Fintype.ofFinite N
  let e : Fin (Nat.card N) ≃ N := (Finite.equivFin N).symm
  refine card_tensor_le_mu (R := R) M N e ?_
  rw [eq_top_iff]
  intro x _
  exact Submodule.subset_span ⟨e.symm x, by simp⟩

/-- A surjection onto `R` splits: `A ≃ ker f × R`. -/
def splitOfSurj {A : Type*} [AddCommGroup A] [Module R A] (f : A →ₗ[R] R) (a : A) (ha : f a = 1) :
    A ≃ₗ[R] (LinearMap.ker f) × R where
  toFun x := (⟨x - f x • a, by simp [ha]⟩, f x)
  invFun y := (y.1 : A) + y.2 • a
  map_add' x y := by
    ext
    · simp only [map_add, LinearMap.ker, Submodule.coe_add, Prod.fst_add]
      simp [add_smul]; abel
    · simp
  map_smul' r x := by
    ext
    · simp [smul_sub, smul_smul]
    · simp
  left_inv x := by simp
  right_inv y := by
    obtain ⟨⟨k, hk⟩, t⟩ := y
    have hk' : f k = 0 := hk
    ext
    · simp [hk', ha]
    · simp [hk', ha]

/-- **Order of `A ⊗ B` for `A, B` with surjections onto `R`.** -/
theorem card_tensor_split_le {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [Finite R] [Finite A] [Finite B] (fA : A →ₗ[R] R) (fB : B →ₗ[R] R)
    (hA : Function.Surjective fA) (hB : Function.Surjective fB) :
    Nat.card (A ⊗[R] B) ≤ Nat.card R * Nat.card (LinearMap.ker fB) * Nat.card (LinearMap.ker fA) *
      Nat.card (LinearMap.ker fA) ^ Nat.card (LinearMap.ker fB) := by
  obtain ⟨a, ha⟩ := hA 1
  obtain ⟨b, hb⟩ := hB 1
  set KA := LinearMap.ker fA
  set KB := LinearMap.ker fB
  have e : A ⊗[R] B ≃ₗ[R] ((KA ⊗[R] KB × KA ⊗[R] R) × (R ⊗[R] KB × R ⊗[R] R)) :=
    TensorProduct.congr (splitOfSurj fA a ha) (splitOfSurj fB b hb) ≪≫ₗ
      TensorProduct.prodLeft R R _ _ _ ≪≫ₗ
      LinearEquiv.prodCongr (TensorProduct.prodRight R R _ _ _) (TensorProduct.prodRight R R _ _ _)
  have e2 : ((KA ⊗[R] KB × KA ⊗[R] R) × (R ⊗[R] KB × R ⊗[R] R)) ≃ₗ[R]
      ((KA ⊗[R] KB × KA) × (KB × R)) :=
    LinearEquiv.prodCongr (LinearEquiv.prodCongr (LinearEquiv.refl R _) (TensorProduct.rid R KA))
      (LinearEquiv.prodCongr (TensorProduct.lid R KB) (TensorProduct.lid R R))
  have h1 := card_tensor_le (R := R) KA KB
  rw [Nat.card_congr (e ≪≫ₗ e2).toEquiv]
  simp only [Nat.card_prod]
  calc Nat.card (KA ⊗[R] KB) * Nat.card KA * (Nat.card KB * Nat.card R)
      ≤ Nat.card KA ^ Nat.card KB * Nat.card KA * (Nat.card KB * Nat.card R) := by gcongr
    _ = _ := by ring

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Tb =====
section

/-!
# S4-MomentB, item 6b (B5): counting `H²_c ⊗ H²_c`

* `card_ker_le_of_surj`: `|A| ≤ |R| · Q` and `f : A ↠ R` give `|ker f| ≤ Q`;
* **`card_tensor_trace_le`**: `|A ⊗ B| ≤ |R| · (Q · Q · Q^Q)` for `A, B` with surjections to `R` and `|A|, |B| ≤ |R| · Q`;
* `card_eq_pow_of_level`: `Λ = O ⧸ 𝔪^n` (through `algebraMap`) has `|Λ| = |O ⧸ 𝔪|^n`.
-/

set_option autoImplicit false

open TensorProduct IsLocalRing

noncomputable section

namespace RamanujanPetersson.MomentB

theorem card_ker_le_of_surj {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Finite R] [Finite A]
    (f : A →ₗ[R] R) (hf : Function.Surjective f) {Q : ℕ} (h : Nat.card A ≤ Nat.card R * Q) :
    Nat.card (LinearMap.ker f) ≤ Q := by
  obtain ⟨a, ha⟩ := hf 1
  have e := Nat.card_congr (splitOfSurj f a ha).toEquiv
  rw [Nat.card_prod] at e
  have hR : 0 < Nat.card R := Nat.card_pos
  rw [e, mul_comm (Nat.card R)] at h
  exact Nat.le_of_mul_le_mul_right h hR

/-- **`|A ⊗ B| ≤ |R| · (Q · Q · Q^Q)`** when `A, B` map onto `R` and `|A|, |B| ≤ |R| · Q`. -/
theorem card_tensor_trace_le {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [Finite R] [Finite A] [Finite B] (fA : A →ₗ[R] R) (fB : B →ₗ[R] R)
    (hA : Function.Surjective fA) (hB : Function.Surjective fB) {Q : ℕ}
    (hcA : Nat.card A ≤ Nat.card R * Q) (hcB : Nat.card B ≤ Nat.card R * Q) :
    Nat.card (A ⊗[R] B) ≤ Nat.card R * (Q * Q * Q ^ Q) := by
  have kA := card_ker_le_of_surj fA hA hcA
  have kB := card_ker_le_of_surj fB hB hcB
  have hpos : 0 < Nat.card (LinearMap.ker fA) := Nat.card_pos
  have hQ : 1 ≤ Q := hpos.trans_le kA
  have h3 : Nat.card (LinearMap.ker fA) ^ Nat.card (LinearMap.ker fB) ≤ Q ^ Q :=
    (Nat.pow_le_pow_left kA _).trans (Nat.pow_le_pow_right hQ kB)
  calc Nat.card (A ⊗[R] B)
      ≤ Nat.card R * Nat.card (LinearMap.ker fB) * Nat.card (LinearMap.ker fA) *
          Nat.card (LinearMap.ker fA) ^ Nat.card (LinearMap.ker fB) := card_tensor_split_le fA fB hA hB
    _ ≤ Nat.card R * Q * Q * Q ^ Q :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl kB) kA) h3
    _ = Nat.card R * (Q * Q * Q ^ Q) := by ring

end RamanujanPetersson.MomentB

end

end


