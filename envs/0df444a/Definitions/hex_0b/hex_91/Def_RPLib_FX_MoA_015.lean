-- Prove2me | Definitions.hex_0b.hex_91.Def_RPLib_FX_MoA_015
-- name    : RPLib_FX_MoA_015
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T05:01:32.661347+00:00
-- url     : https://prove2.me/theorems/0b918c22-052c-5d03-92e9-e89b9de05911
-- title:
--   Katz's fourth-moment reduction, library file 015
-- statement:
--   File 015 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentA_Sw`: S4-MomentA, file 1: towers of affine lines over a compactified base, and their swap
--   * `S4.Def_RP_MomentA_Thf`: S4-MomentA, file 15: the total function in the coordinates of `A² × A^k`
--   * `S4.Def_RP_MomentA_Ext`: S4-MomentA, file 17: the outside coefficients come from `A^k`
--   * `S4.Def_RP_MomentA_Csh`: S4-MomentA, file 20: the coefficient sheaf of the tower on `A² × A^k`
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_49.hex_85.Def_RPLib_FX_MoA_003
import Definitions.hex_07.hex_90.Def_RPLib_FX_MoA_006
import Definitions.hex_66.hex_eb.Def_RPLib_FX_MoA_008

/-!
# Katz's fourth-moment reduction, library file 015

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentA_Sw`: S4-MomentA, file 1: towers of affine lines over a compactified base, and their swap
* `S4.Def_RP_MomentA_Thf`: S4-MomentA, file 15: the total function in the coordinates of `A² × A^k`
* `S4.Def_RP_MomentA_Ext`: S4-MomentA, file 17: the outside coefficients come from `A^k`
* `S4.Def_RP_MomentA_Csh`: S4-MomentA, file 20: the coefficient sheaf of the tower on `A² × A^k`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentA_Sw =====
section

/-!
# S4-MomentA, file 1: towers of affine lines over a compactified base, and their swap

For `d : Cpt gS` (a compactification of `gS : S ⟶ Spec K`) the tower `ovX d k = A¹ ×_K (A¹ ×_K (⋯ ×_K S))` with its
structure map `ovf d k` and compactification `ovCpt d k` (`ovData`, the pattern of `AnData`).
* `pb12`, **`prodSwap12 c0 c d : CptIso (c0.prod (c.prod d)) (c.prod (c0.prod d))`**;
* `prodPt d : CptIso (d.prod (Cpt.ofProper (𝟙 _))) d`;
* **`thD d k : CptIso (d.prod (An.cpt K k)) (ovCpt d k)`** over `𝟙`: `S ×_K A^k ≅ A^1 ×_K ⋯ ×_K S`, with the coordinate
  rules `th_zero`, `th_fst` (first coordinate), `th_snd` (recursion).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA

universe u

section Swap

end Swap

section Cpts

end Cpts

section ProdX

end ProdX

section Tower

variable {K : Type u} [Field K] {S : Scheme.{u}} {gS : S ⟶ Spec (CommRingCat.of K)} (d : Cpt gS)

/-- **`S ×_K A^k ≅ A¹ ×_K (⋯ ×_K S)`** with its compactifications, over `𝟙 (Spec K)`. -/
def thD : (k : ℕ) → {D : CptIso (d.prod (An.cpt K k)) (ovCpt d k) // D.eB = Iso.refl _}
  | 0 => ⟨prodPt d, rfl⟩
  | k + 1 => ⟨isoTrans (prodSwap12 d (A1.cpt K) (An.cpt K k))
      (cptIsoProd (isoRefl (A1.cpt K)) (thD k).1 (thD k).2.symm), by
        change Iso.refl _ ≪≫ (thD k).1.eB = _
        rw [(thD k).2]
        exact Iso.refl_trans _⟩

/-- `S ×_K A^k ⟶ A¹ ×_K (⋯ ×_K S)`. -/
abbrev th (k : ℕ) : pullback gS (An.toSpecK K k) ⟶ ovX d k := (thD d k).1.eX.hom

theorem th_zero : th d 0 = pullback.fst gS (𝟙 _) := rfl

theorem th_succ (k : ℕ) : th d (k + 1) = pb12Hom gS (A1.toSpecK K) (An.toSpecK K k) rfl rfl ≫
    (cptIsoProd (isoRefl (A1.cpt K)) (thD d k).1 (thD d k).2.symm).eX.hom := rfl

/-- The first coordinate of `th (k + 1)` is the first coordinate of `A^(k+1)`. -/
theorem th_fst (k : ℕ) : th d (k + 1) ≫ pullback.fst (A1.toSpecK K) (ovf d k) =
    pullback.snd gS (An.toSpecK K (k + 1)) ≫ pullback.fst (A1.toSpecK K) (An.toSpecK K k) := by
  rw [th_succ, Category.assoc]
  refine (congrArg (pb12Hom gS (A1.toSpecK K) (An.toSpecK K k) rfl rfl ≫ ·)
    (cptIsoProd_eX_fst (isoRefl (A1.cpt K)) (thD d k).1 (thD d k).2.symm)).trans ?_
  refine (congrArg (pb12Hom gS (A1.toSpecK K) (An.toSpecK K k) rfl rfl ≫ ·) (Category.comp_id _)).trans ?_
  exact pb12Hom_fst gS (A1.toSpecK K) (An.toSpecK K k) rfl rfl

/-- `S ×_K A^(k+1) ⟶ S ×_K A^k`. -/
abbrev thR (k : ℕ) : pullback gS (An.toSpecK K (k + 1)) ⟶ pullback gS (An.toSpecK K k) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd (A1.toSpecK K) (An.toSpecK K k))
    (by rw [pullback.condition, Category.assoc]; rfl)

theorem thR_fst (k : ℕ) : thR (gS := gS) k ≫ pullback.fst gS (An.toSpecK K k) = pullback.fst gS _ :=
  pullback.lift_fst _ _ _

theorem thR_snd (k : ℕ) : thR (gS := gS) k ≫ pullback.snd gS (An.toSpecK K k) =
    pullback.snd gS _ ≫ pullback.snd (A1.toSpecK K) (An.toSpecK K k) :=
  pullback.lift_snd _ _ _

/-- The other coordinates of `th (k + 1)` are those of `th k`. -/
theorem th_snd (k : ℕ) : th d (k + 1) ≫ pullback.snd (A1.toSpecK K) (ovf d k) = thR k ≫ th d k := by
  rw [th_succ, Category.assoc]
  refine (congrArg (pb12Hom gS (A1.toSpecK K) (An.toSpecK K k) rfl rfl ≫ ·)
    (cptIsoProd_eX_snd (isoRefl (A1.cpt K)) (thD d k).1 (thD d k).2.symm)).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ th d k) ?_)
  apply pullback.hom_ext
  · rw [Category.assoc, pb12Hom_snd_fst, thR_fst]
    rfl
  · rw [Category.assoc, pb12Hom_snd_snd, thR_snd]
    rfl

/-- `th` is over the base `S`. -/
theorem th_ovP : (k : ℕ) → th d k ≫ ovP d k = pullback.fst gS (An.toSpecK K k)
  | 0 => Category.comp_id _
  | k + 1 => by
    rw [ovP_succ, ← Category.assoc, th_snd, Category.assoc, th_ovP k, thR_fst]

end Tower

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Thf =====
section

/-!
# S4-MomentA, file 15: the total function in the coordinates of `A² × A^k`

Along `th d k : A² × A^k ≅ ovX d k` the total function of the tower becomes a linear form in the
two coordinates of the base `A²`:
* **`anSum P k`** `= Σ_j P j (T_j)` on `A^k`;
* **`th_totF`**: `th^♯ (totF k) = lin2 (anSum Q k) (anSum R k) + pr₂^♯ (anSum P k)` for the family
  `Fn j = famFn (P j) (Q j) (R j) T1A T2A`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.FourierA

section AnSum

variable (K : Type) [Field K] [IsAlgClosed K]

/-- `thR^♯` of a linear form is the linear form in the pulled back coefficients. -/
theorem thR_lin2 (k : ℕ) (a b : Γ(An K k, ⊤)) :
    (thR (gS := An.toSpecK K 2) k).appTop.hom (lin2 K (An.toSpecK K k) a b) =
      lin2 K (An.toSpecK K (k + 1)) ((An.proj K k).appTop.hom a) ((An.proj K k).appTop.hom b) := by
  rw [lin2, lin2, map_add, map_mul, map_mul, ← appTop_comp_apply, ← appTop_comp_apply,
    ← appTop_comp_apply, ← appTop_comp_apply, thR_fst, thR_snd, appTop_comp_apply,
    appTop_comp_apply]
  rfl

end AnSum

section Th

variable (K : Type) [Field K] [IsAlgClosed K] (d : Cpt (An.toSpecK K 2)) (P Q R : ℕ → K[X])

omit [IsAlgClosed K] in
/-- The new coordinate of `th (k+1) ≫ bcM`. -/
theorem th_bcM_fst (k : ℕ) :
    (th d (k + 1) ≫ bcM K (An.toSpecK K 2) (ovf d k) (ovP d k) (ovP_comp d k)) ≫
        pullback.fst (A1.toSpecK K) (An.toSpecK K 2) =
      pullback.snd (An.toSpecK K 2) (An.toSpecK K (k + 1)) ≫ anFst K k := by
  rw [Category.assoc, bcM_fst]
  exact th_fst d k

omit [IsAlgClosed K] in
/-- `th (k+1) ≫ bcM` is the first projection on the base `A²`. -/
theorem th_bcM_snd (k : ℕ) :
    (th d (k + 1) ≫ bcM K (An.toSpecK K 2) (ovf d k) (ovP d k) (ovP_comp d k)) ≫
        pullback.snd (A1.toSpecK K) (An.toSpecK K 2) =
      pullback.fst (An.toSpecK K 2) (An.toSpecK K (k + 1)) := by
  rw [Category.assoc, bcM_snd, ← Category.assoc, th_snd, Category.assoc, th_ovP, thR_fst]

omit [IsAlgClosed K] in
/-- The `k`-th member of the family in the coordinates of `A² × A^(k+1)`. -/
theorem th_bcM_famFn (k : ℕ) (a b c : K[X]) :
    (th d (k + 1) ≫ bcM K (An.toSpecK K 2) (ovf d k) (ovP d k) (ovP_comp d k)).appTop.hom
        (famFn K (An.toSpecK K 2) a b c (T1A K) (T2A K)) =
      (pullback.snd (An.toSpecK K 2) (An.toSpecK K (k + 1))).appTop.hom
          ((anFst K k).appTop.hom (γA K[X] a)) +
        (pullback.fst (An.toSpecK K 2) (An.toSpecK K (k + 1))).appTop.hom (T1A K) *
          (pullback.snd (An.toSpecK K 2) (An.toSpecK K (k + 1))).appTop.hom
            ((anFst K k).appTop.hom (γA K[X] b)) +
        (pullback.fst (An.toSpecK K 2) (An.toSpecK K (k + 1))).appTop.hom (T2A K) *
          (pullback.snd (An.toSpecK K 2) (An.toSpecK K (k + 1))).appTop.hom
            ((anFst K k).appTop.hom (γA K[X] c)) := by
  rw [famFn, liftT, liftT, liftT, liftP, liftP, map_add, map_add, map_mul, map_mul,
    ← appTop_comp_apply, ← appTop_comp_apply, ← appTop_comp_apply, ← appTop_comp_apply,
    ← appTop_comp_apply, th_bcM_fst, th_bcM_snd, appTop_comp_apply, appTop_comp_apply,
    appTop_comp_apply]

/-- **The total function of the tower in the coordinates of `A² × A^k`.** -/
theorem th_totF : (k : ℕ) →
    (th d k).appTop.hom
        (totF K d (fun j => famFn K (An.toSpecK K 2) (P j) (Q j) (R j) (T1A K) (T2A K)) k) =
      lin2 K (An.toSpecK K k) (anSum K Q k) (anSum K R k) +
        (pullback.snd (An.toSpecK K 2) (An.toSpecK K k)).appTop.hom (anSum K P k)
  | 0 => by simp [totF, anSum, lin2]
  | k + 1 =>
    have h1 := (appTop_comp_apply (th d (k + 1))
        (bcM K (An.toSpecK K 2) (ovf d k) (ovP d k) (ovP_comp d k))
        (famFn K (An.toSpecK K 2) (P k) (Q k) (R k) (T1A K) (T2A K))).symm.trans
      (th_bcM_famFn K d k (P k) (Q k) (R k))
    have h2 := (appTop_comp_apply (th d (k + 1)) (pullback.snd (A1.toSpecK K) (ovf d k))
        (totF K d (fun j => famFn K (An.toSpecK K 2) (P j) (Q j) (R j) (T1A K) (T2A K)) k)).symm.trans
      (by rw [th_snd, appTop_comp_apply, th_totF k, map_add, thR_lin2, ← appTop_comp_apply,
            thR_snd, appTop_comp_apply]
          rfl :
        (th d (k + 1) ≫ pullback.snd (A1.toSpecK K) (ovf d k)).appTop.hom
            (totF K d (fun j => famFn K (An.toSpecK K 2) (P j) (Q j) (R j) (T1A K) (T2A K)) k) =
          lin2 K (An.toSpecK K (k + 1)) ((An.proj K k).appTop.hom (anSum K Q k))
              ((An.proj K k).appTop.hom (anSum K R k)) +
            (pullback.snd (An.toSpecK K 2) (An.toSpecK K (k + 1))).appTop.hom
              ((An.proj K k).appTop.hom (anSum K P k)))
    (map_add (th d (k + 1)).appTop.hom
          ((bcM K (An.toSpecK K 2) (ovf d k) (ovP d k) (ovP_comp d k)).appTop.hom
            (famFn K (An.toSpecK K 2) (P k) (Q k) (R k) (T1A K) (T2A K)))
          ((pullback.snd (A1.toSpecK K) (ovf d k)).appTop.hom
            (totF K d (fun j => famFn K (An.toSpecK K 2) (P j) (Q j) (R j) (T1A K) (T2A K)) k))).trans
      ((congrArg₂ (· + ·) h1 h2).trans (by
        rw [anSum, anSum, anSum, lin2, lin2, map_add, map_add, map_add, mul_add, mul_add]
        ring))

end Th

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Ext =====
section

/-!
# S4-MomentA, file 17: the outside coefficients come from `A^k`

* **`anExt k`** `= ⊗_j T_j^*(M j)` on `A^k`;
* **`th_extSh`**: `th^*(extSh k) ≅ pr₂^*(anExt k)` -- the coefficients outside the character are
  pulled back from the `A^k` factor of `A² × A^k`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4

section Ext

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] (M : ℕ → EtSh Λ (A1 K))

variable (d : Cpt (An.toSpecK K 2))

/-- **The outside coefficients of the tower are pulled back from `A^k`.** -/
def th_extSh : (k : ℕ) → (pull (th d k) Λ).obj (extSh K Λ d M k) ≅
    (pull (pullback.snd (An.toSpecK K 2) (An.toSpecK K k)) Λ).obj (anExt K Λ M k)
  | 0 => (EtPBC.EtMV.pullUnit Λ (th d 0)).symm ≪≫ EtPBC.EtMV.pullUnit Λ (pullback.snd (An.toSpecK K 2) (An.toSpecK K 0))
  | k + 1 =>
    pullTensIsoGen Λ (th d (k + 1)) _ _ ≪≫
      tensorIso
        (((pullCompIso' Λ (th d (k + 1)) (pullback.fst (A1.toSpecK K) (ovf d k)) _ rfl).app
              (M k)).symm ≪≫
          ((pullCongr Λ (th_fst d k)).app (M k)) ≪≫
          (pullCompIso' Λ (pullback.snd (An.toSpecK K 2) (An.toSpecK K (k + 1))) (anFst K k) _
            rfl).app (M k))
        (((pullCompIso' Λ (th d (k + 1)) (pullback.snd (A1.toSpecK K) (ovf d k)) _ rfl).app
              (extSh K Λ d M k)).symm ≪≫
          ((pullCongr Λ (th_snd d k)).app (extSh K Λ d M k)) ≪≫
          (pullCompIso' Λ (thR (gS := An.toSpecK K 2) k) (th d k) _ rfl).app (extSh K Λ d M k) ≪≫
          (pull (thR (gS := An.toSpecK K 2) k) Λ).mapIso (th_extSh k) ≪≫
          ((pullCompIso' Λ (thR (gS := An.toSpecK K 2) k)
              (pullback.snd (An.toSpecK K 2) (An.toSpecK K k)) _ rfl).app (anExt K Λ M k)).symm ≪≫
          ((pullCongr Λ (thR_snd (gS := An.toSpecK K 2) k)).app (anExt K Λ M k)) ≪≫
          (pullCompIso' Λ (pullback.snd (An.toSpecK K 2) (An.toSpecK K (k + 1)))
            (An.proj K k) _ rfl).app (anExt K Λ M k)) ≪≫
      (pullTensIsoGen Λ (pullback.snd (An.toSpecK K 2) (An.toSpecK K (k + 1))) _ _).symm

end Ext

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Csh =====
section

/-!
# S4-MomentA, file 20: the coefficient sheaf of the tower on `A² × A^k`

**`coefIso`**: `th^*(ovW k) ≅ L_ψ(lin2 (anSum Q k) (anSum R k)) ⊗ pr₂^*(L_ψ(anSum P k) ⊗ anExt k)`
for the family `Fn j = famFn (P j) (Q j) (R j) T1A T2A`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.FourierA

section Csh

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ) (d : Cpt (An.toSpecK K 2)) (P Q R : ℕ → K[X])
  (M : ℕ → EtSh Λ (A1 K))

omit [IsAlgClosed K] in
theorem th_ovf (k : ℕ) : th d k ≫ ovf d k =
    pullback.snd (An.toSpecK K 2) (An.toSpecK K k) ≫ An.toSpecK K k := by
  rw [← ovP_comp, ← Category.assoc, th_ovP, pullback.condition]

/-- **The coefficient sheaf of the tower on `A² × A^k`.** -/
def coefIso (k : ℕ) :
    (pull (th d k) Λ).obj
        (ovW Fq Λ ψ d (fun j => famFn K (An.toSpecK K 2) (P j) (Q j) (R j) (T1A K) (T2A K)) M k) ≅
      Lpsi Fq Λ ψ _ (ι2 K (An.toSpecK K k) Fq) (lin2 K (An.toSpecK K k) (anSum K Q k) (anSum K R k)) ⊗
        (pull (pullback.snd (An.toSpecK K 2) (An.toSpecK K k)) Λ).obj (coefW Fq K Λ ψ P M k) :=
  (pull (th d k) Λ).mapIso (totIso Fq K Λ ψ d _ M k) ≪≫
    pullTensIsoGen Λ (th d k) _ _ ≪≫
    tensorIso
      (pullLpsiIso Fq Λ ψ (th d k) _ _ ≪≫
        lpsiCongr Fq Λ ψ ((ιOf_comp Fq K (th d k) (ovf d k)).trans (by rw [th_ovf]))
          (th_totF K d P Q R k) ≪≫
        sumIso Fq Λ ψ _ _ _ _)
      (th_extSh K Λ M d k) ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso _
      (whiskerRightIso
          (lpsiCongr Fq Λ ψ (ιOf_comp Fq K _ _).symm rfl ≪≫
            (pullLpsiIso Fq Λ ψ (pullback.snd (An.toSpecK K 2) (An.toSpecK K k)) _ _).symm) _ ≪≫
        (pullTensIsoGen Λ _ _ _).symm)

end Csh

end RamanujanPetersson.MomentA

end

end


