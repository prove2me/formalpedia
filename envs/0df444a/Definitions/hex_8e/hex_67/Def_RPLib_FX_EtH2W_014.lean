-- Prove2me | Definitions.hex_8e.hex_67.Def_RPLib_FX_EtH2W_014
-- name    : RPLib_FX_EtH2W_014
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:21:56.111146+00:00
-- url     : https://prove2.me/theorems/8e6773e5-b3e5-55af-ac80-37effbd6d528
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 014
-- statement:
--   File 014 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_MV`: S4-EtCompact: the Mayer-Vietoris sequence for a Zariski cover (O8c, file M1)
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_62.hex_69.Def_RPLib_FX_EtH2W_012

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 014

Declarations of the formalization of H^2_c(A^1_k, G) = 0 for lisse étale sheaves G of Λ-modules on the
affine line over an algebraically closed field k algebraic over a finite field (l^m Λ = 0, l invertible
in k) whose generic stalk has no nonzero vector fixed by the absolute wild inertia at infinity: compact
supports through the chart of P^1, specialization and Galois action on stalks, the absolute wild inertia
subgroup, and the local vanishing at infinity, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_* and RPLib_FX_EtArtinVan_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_MV`: S4-EtCompact: the Mayer-Vietoris sequence for a Zariski cover (O8c, file M1)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_MV =====
section

/-!
# S4-EtCompact: the Mayer-Vietoris sequence for a Zariski cover (O8c, file M1)

* `mvS F U V`: the short complex `j_{U⊓V!}F ⟶ j_{U!}F ⊞ j_{V!}F ⟶ F`; **`mvS_shortExact`** when `U ∪ V = X`.
* `subsingleton_ext_biprod`, **`precomp_extClass_bijective`**: `Ext` out of a biproduct; the connecting map of the
  contravariant `Ext` sequence is bijective when the middle terms vanish.
* `cutExt j G n : Ext^n(j_{U!}Λ_U, G) ≃ H^n(U, G|_U)`, `cutH j n`, `cutHOpen W n`.
* **`P1.h2Equiv`**: `H^2(P^1, Λ) ≃ H^1(U ⊓ V, Λ)` for the two standard charts, when `H^1(A^1, Λ) = H^2(A^1, Λ) = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe w v u

section ExtGen

end ExtGen

section MV

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- **Mayer-Vietoris**: `0 ⟶ j_{U⊓V!}F ⟶ j_{U!}F ⊞ j_{V!}F ⟶ F ⟶ 0` is short exact when `U ∪ V = X`. -/
theorem mvS_shortExact {F : EtSh Λ X} {U V : X.Opens} (hUV : ∀ x : X, x ∈ U ∨ x ∈ V) :
    (mvS F U V).ShortExact := by
  have hg : Epi (mvS F U V).g := epi_biprod_desc_openCutι hUV
  have hf : Mono (mvS F U V).f := by
    have e : (mvS F U V).f ≫ biprod.fst ≫ openCutι Λ U F = openCutι Λ (U ⊓ V) F := by
      rw [mvS_f, biprod.lift_fst_assoc, openCutLe_comp]
    have : Mono ((mvS F U V).f ≫ biprod.fst ≫ openCutι Λ U F) := by rw [e]; infer_instance
    exact mono_of_mono _ (biprod.fst ≫ openCutι Λ U F)
  refine ShortComplex.ShortExact.mk' ?_ hf hg
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  obtain ⟨a, ha⟩ : ∃ a, a = kernel.ι (mvS F U V).g ≫ biprod.fst := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = kernel.ι (mvS F U V).g ≫ biprod.snd := ⟨_, rfl⟩
  have hab : a ≫ openCutι Λ U F + b ≫ openCutι Λ V F = 0 := by
    have h0 : kernel.ι (mvS F U V).g ≫ (biprod.fst ≫ openCutι Λ U F + biprod.snd ≫ openCutι Λ V F) = 0 := by
      rw [← biprod.desc_eq]
      exact kernel.condition _
    rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, ← ha, ← hb] at h0
    exact h0
  have hb' : (-b) ≫ openCutι Λ V F = a ≫ openCutι Λ U F := by
    rw [Preadditive.neg_comp, neg_eq_iff_eq_neg, eq_neg_iff_add_eq_zero, add_comm]
    exact hab
  have hq := comp_quotCutπ_inf (a ≫ openCutι Λ U F) a rfl (-b) hb'
  obtain ⟨c, hc⟩ : ∃ c : _ ⟶ openCut Λ (U ⊓ V) F, c ≫ openCutι Λ (U ⊓ V) F = a ≫ openCutι Λ U F :=
    ⟨Abelian.monoLift (openCutι Λ (U ⊓ V) F) (a ≫ openCutι Λ U F) hq, Abelian.monoLift_comp _ _ _⟩
  have hca : c ≫ openCutLe (inf_le_left : U ⊓ V ≤ U) F = a := by
    rw [← cancel_mono (openCutι Λ U F), Category.assoc, openCutLe_comp, hc]
  have hcb : c ≫ openCutLe (inf_le_right : U ⊓ V ≤ V) F = -b := by
    rw [← cancel_mono (openCutι Λ V F), Category.assoc, openCutLe_comp, hc, hb']
  have hcf : c ≫ (mvS F U V).f = kernel.ι (mvS F U V).g := by
    apply biprod.hom_ext
    · rw [Category.assoc, mvS_f, biprod.lift_fst, hca, ha]
    · rw [Category.assoc, mvS_f, biprod.lift_snd, Preadditive.comp_neg, hcb, neg_neg, hb]
  have hid : c ≫ kernel.lift (mvS F U V).g (mvS F U V).f (mvS F U V).zero = 𝟙 _ := by
    rw [← cancel_mono (kernel.ι (mvS F U V).g), Category.assoc, kernel.lift_ι, hcf, Category.id_comp]
  exact epi_of_epi_fac hid

end MV

section Cut

end Cut

section CutOpen

end CutOpen

section P1

end P1

end RamanujanPetersson.EtCompact

end

end


