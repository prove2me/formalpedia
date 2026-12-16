-- Prove2me | Definitions.hex_1c.hex_01.Def_RPLib_FX_EtCupB_013
-- name    : RPLib_FX_EtCupB_013
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T09:08:51.241741+00:00
-- url     : https://prove2.me/theorems/1c01b25b-ab71-5b55-9709-c68cc02c72d9
-- title:
--   Duality for the cup pairing on the affine line, library file 013
-- statement:
--   File 013 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_H2KCj`: S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family
--   * `S4.Def_RP_EtCupB_T1`: S4-EtCup-B, file 4: **an extension `0 → Λ → W → N₁ → 0` on `A¹` with zero connecting map `H¹_c(N₁) → H²_c(Λ)` splits**
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_9f.hex_c6.Def_RPLib_FX_Lisse2D_060

/-!
# Duality for the cup pairing on the affine line, library file 013

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_H2KCj`: S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family
* `S4.Def_RP_EtCupB_T1`: S4-EtCup-B, file 4: **an extension `0 → Λ → W → N₁ → 0` on `A¹` with zero connecting map `H¹_c(N₁) → H²_c(Λ)` splits**
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2C_H2KCj =====
section

/-!
# S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family

* For `γ : S → Γ` and families with `g ∈ J s ↔ γ_s⁻¹ g γ_s ∈ I s` on `Γ`: `cnjS` (`Γ ⊓ J s → Γ ⊓ I s`),
  `z1Cnj` (`c ↦ (h ↦ ρ γ_s (c (γ_s⁻¹ h γ_s)))`), `cnjP` (`(c, b) ↦ (c, ρ γ_s b_s - c γ_s)`), `piCnj_cx1` and
  **`h2KCnj : H2K ρ Γ I →ₗ H2K ρ Γ J`**, **`h2KCnj_bijective`**.
* For `σ : S' ≃ S`: **`h2KRe : H2K ρ Γ (I ∘ σ) ≃ₗ H2K ρ Γ I`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open CurveCoh PerfectCx

section Cnj

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S : Type}

/-- `Γ ⊓ J s → Γ ⊓ I s`, `h ↦ γ_s⁻¹ h γ_s`. -/
def cnjS (γ : S → Γ) (I J : S → Subgroup G)
    (hJ : ∀ (s : S) (g : Γ), (g : G) ∈ J s ↔ (((γ s)⁻¹ * g * γ s : Γ) : G) ∈ I s) (s : S) :
    (Γ ⊓ J s : Subgroup G) →* (Γ ⊓ I s : Subgroup G) where
  toFun h := ⟨(((γ s)⁻¹ * ⟨h, (Subgroup.mem_inf.1 h.2).1⟩ * γ s : Γ) : G),
    Subgroup.mem_inf.2 ⟨Subtype.prop _, (hJ s _).1 (Subgroup.mem_inf.1 h.2).2⟩⟩
  map_one' := Subtype.ext (by
    show (((γ s)⁻¹ * 1 * γ s : Γ) : G) = 1
    rw [mul_one, inv_mul_cancel]
    rfl)
  map_mul' a b := Subtype.ext (by
    show (((γ s)⁻¹ * (⟨a, (Subgroup.mem_inf.1 a.2).1⟩ * ⟨b, (Subgroup.mem_inf.1 b.2).1⟩) * γ s : Γ) : G) =
      (((γ s)⁻¹ * ⟨a, (Subgroup.mem_inf.1 a.2).1⟩ * γ s : Γ) : G) *
        (((γ s)⁻¹ * ⟨b, (Subgroup.mem_inf.1 b.2).1⟩ * γ s : Γ) : G)
    rw [← Subgroup.coe_mul]
    congr 1
    group)

variable (γ : S → Γ) (I J : S → Subgroup G)
  (hJ : ∀ (s : S) (g : Γ), (g : G) ∈ J s ↔ (((γ s)⁻¹ * g * γ s : Γ) : G) ∈ I s)

theorem coe_cnjS (s : S) (h : (Γ ⊓ J s : Subgroup G)) :
    ((cnjS Γ γ I J hJ s h : (Γ ⊓ I s : Subgroup G)) : G) =
      (((γ s)⁻¹ * ⟨h, (Subgroup.mem_inf.1 h.2).1⟩ * γ s : Γ) : G) := rfl

theorem continuous_cnjS (s : S) : Continuous (cnjS Γ γ I J hJ s) := by
  refine Continuous.subtype_mk ?_ _
  show Continuous fun h : (Γ ⊓ J s : Subgroup G) =>
    (((γ s : G)⁻¹ * (h : G)) * (γ s : G))
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

theorem rho_cnjS (s : S) (h : (Γ ⊓ J s : Subgroup G)) (x : M) :
    ρ (γ s) (ρ (cnjS Γ γ I J hJ s h) x) = ρ h (ρ (γ s) x) := by
  rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, coe_cnjS]
  have e : (γ s : G) * (((γ s)⁻¹ * ⟨h, (Subgroup.mem_inf.1 h.2).1⟩ * γ s : Γ) : G) = (h : G) * (γ s : G) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  rw [e]

/-- Conjugation of cocycles: `c ↦ (h ↦ ρ γ_s (c (γ_s⁻¹ h γ_s)))`. -/
def z1Cnj (s : S) : Z1 ρ (Γ ⊓ I s) →ₗ[k] Z1 ρ (Γ ⊓ J s) where
  toFun c := ⟨fun h => ρ (γ s) ((c : (Γ ⊓ I s : Subgroup G) → M) (cnjS Γ γ I J hJ s h)), (mem_Z1 ρ _ _).2
    ⟨(((mem_Z1 ρ _ _).1 c.2).1.comp_continuous (continuous_cnjS Γ γ I J hJ s)).comp (ρ (γ s)),
      fun a b => by
        show ρ (γ s) ((c : (Γ ⊓ I s : Subgroup G) → M) (cnjS Γ γ I J hJ s (a * b))) =
          ρ (γ s) ((c : (Γ ⊓ I s : Subgroup G) → M) (cnjS Γ γ I J hJ s a)) +
            ρ a (ρ (γ s) ((c : (Γ ⊓ I s : Subgroup G) → M) (cnjS Γ γ I J hJ s b)))
        rw [map_mul, ((mem_Z1 ρ _ _).1 c.2).2, map_add, rho_cnjS]⟩⟩
  map_add' c d := Subtype.ext (funext fun h => map_add (ρ (γ s)) _ _)
  map_smul' r c := Subtype.ext (funext fun h => map_smul (ρ (γ s)) r _)

theorem z1Cnj_apply (s : S) (c : Z1 ρ (Γ ⊓ I s)) (h : (Γ ⊓ J s : Subgroup G)) :
    (z1Cnj ρ Γ γ I J hJ s c : (Γ ⊓ J s : Subgroup G) → M) h =
      ρ (γ s) ((c : (Γ ⊓ I s : Subgroup G) → M) (cnjS Γ γ I J hJ s h)) := rfl

/-- Conjugation on the boundary terms. -/
def piCnj : ((s : S) → Z1 ρ (Γ ⊓ I s)) →ₗ[k] ((s : S) → Z1 ρ (Γ ⊓ J s)) :=
  LinearMap.pi fun s => z1Cnj ρ Γ γ I J hJ s ∘ₗ LinearMap.proj s

theorem piCnj_apply (x : (s : S) → Z1 ρ (Γ ⊓ I s)) (s : S) :
    piCnj ρ Γ γ I J hJ x s = z1Cnj ρ Γ γ I J hJ s (x s) := rfl

/-- Conjugation on the degree-1 term. -/
def cnjP (p : Z1 ρ Γ × (S → M)) : Z1 ρ Γ × (S → M) :=
  (p.1, fun s => ρ (γ s) (p.2 s) - (p.1 : Γ → M) (γ s))

/-- For a cocycle on `Γ`: `ρ γ (c (γ⁻¹ x γ)) = c x + ρ x (c γ) - c γ`. -/
theorem cocycle_conj {c : Γ → M} (hc : c ∈ Z1 ρ Γ) (η x : Γ) :
    ρ η (c (η⁻¹ * x * η)) = c x + ρ x (c η) - c η := by
  have h1 := ((mem_Z1 ρ Γ c).1 hc).2 η (η⁻¹ * x * η)
  have h2 := ((mem_Z1 ρ Γ c).1 hc).2 x η
  have e : η * (η⁻¹ * x * η) = x * η := by group
  rw [e, h2] at h1
  rw [h1]
  abel

variable (hρ : IsOpen (ρ.ker : Set G))

theorem piCnj_cx1 (p : Z1 ρ Γ × (S → M)) :
    piCnj ρ Γ γ I J hJ (cx1 ρ Γ I hρ p) = cx1 ρ Γ J hρ (cnjP ρ Γ γ p) := by
  funext s
  refine Subtype.ext (funext fun h => ?_)
  rw [piCnj_apply, z1Cnj_apply, cx1_apply, cx1_apply]
  have hc := cocycle_conj ρ Γ p.1.2 (γ s) ⟨h, (Subgroup.mem_inf.1 h.2).1⟩
  have e1 : ((⟨(cnjS Γ γ I J hJ s h : G), (Subgroup.mem_inf.1 (cnjS Γ γ I J hJ s h).2).1⟩ : Γ)) =
      (γ s)⁻¹ * ⟨h, (Subgroup.mem_inf.1 h.2).1⟩ * γ s := rfl
  rw [e1, map_sub, hc, map_sub, rho_cnjS]
  show _ = (p.1 : Γ → M) _ - (ρ h (ρ (γ s) (p.2 s) - (p.1 : Γ → M) (γ s)) - (ρ (γ s) (p.2 s) - (p.1 : Γ → M) (γ s)))
  rw [map_sub]
  abel

theorem piCnj_range_le : (LinearMap.range (cx1 ρ Γ I hρ)).map (piCnj ρ Γ γ I J hJ) ≤
    LinearMap.range (cx1 ρ Γ J hρ) := by
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
  exact ⟨cnjP ρ Γ γ p, (piCnj_cx1 ρ Γ γ I J hJ hρ p).symm⟩

/-- **`H2K` under conjugation of the inertia family.** -/
def h2KCnj : H2K ρ Γ I hρ →ₗ[k] H2K ρ Γ J hρ :=
  (LinearMap.range (cx1 ρ Γ I hρ)).mapQ (LinearMap.range (cx1 ρ Γ J hρ)) (piCnj ρ Γ γ I J hJ)
    (Submodule.map_le_iff_le_comap.1 (piCnj_range_le ρ Γ γ I J hJ hρ))

include hJ in
theorem hJinv : ∀ (s : S) (g : Γ), (g : G) ∈ I s ↔ ((((γ s)⁻¹)⁻¹ * g * (γ s)⁻¹ : Γ) : G) ∈ J s := by
  intro s g
  rw [hJ s, inv_inv]
  have e : (γ s)⁻¹ * (γ s * g * (γ s)⁻¹) * γ s = g := by group
  rw [e]

theorem cnjS_cnjS_inv (s : S) (g : (Γ ⊓ I s : Subgroup G)) :
    cnjS Γ γ I J hJ s (cnjS Γ (fun s => (γ s)⁻¹) J I (hJinv Γ γ I J hJ) s g) = g := by
  apply Subtype.ext
  show (γ s : G)⁻¹ * (((γ s : G)⁻¹)⁻¹ * (g : G) * (γ s : G)⁻¹) * (γ s : G) = g
  group

theorem h2KCnj_inv_comp (x : H2K ρ Γ I hρ) :
    h2KCnj ρ Γ (fun s => (γ s)⁻¹) J I (hJinv Γ γ I J hJ) hρ (h2KCnj ρ Γ γ I J hJ hρ x) = x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine congrArg Submodule.Quotient.mk (funext fun s => Subtype.ext (funext fun g => ?_))
  show ρ ((γ s)⁻¹ : Γ) (ρ (γ s) ((y s : (Γ ⊓ I s : Subgroup G) → M)
    (cnjS Γ γ I J hJ s (cnjS Γ (fun s => (γ s)⁻¹) J I (hJinv Γ γ I J hJ) s g)))) =
      (y s : (Γ ⊓ I s : Subgroup G) → M) g
  rw [cnjS_cnjS_inv, ← Module.End.mul_apply, ← map_mul, ← Subgroup.coe_mul, inv_mul_cancel,
    Subgroup.coe_one, map_one, Module.End.one_apply]

/-- **`h2KCnj` is injective.** -/
theorem h2KCnj_injective : Function.Injective (h2KCnj ρ Γ γ I J hJ hρ) :=
  Function.LeftInverse.injective (h2KCnj_inv_comp ρ Γ γ I J hJ hρ)

end Cnj

section Re

end Re

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtCupB_T1 =====
section

/-!
# S4-EtCup-B, file 4: **an extension `0 → Λ → W → N₁ → 0` on `A¹` with zero connecting map `H¹_c(N₁) → H²_c(Λ)` splits**

`Λ` finite, self-injective, killed by `l^m`. If `x ∘ [j_! S] = 0` for all `x ∈ Ext¹(Λ_P, j_! N₁)` then
`H²_c(Λ) → H²_c(W)` is injective (`hcMapU_injective_of_extClass`), hence `Λ = Λ_{π₁} → W_{π₁}` is injective
(`cG_natural`, `cG_bijective'`); a retraction of it composed with `q_W : W → (W_{π₁})_X` splits `S`:
**`exists_retraction`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial Abelian

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA
  RamanujanPetersson.EtH2C GenBr

section Les

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-- If `x ∘ [j_! S] = 0` for all `x ∈ Ext^n(Λ_P, j_! S.X₃)`, then `H^{n+1}_c(S.f)` is injective. -/
theorem hcMapU_injective_of_extClass {S : ShortComplex (EtSh Λ X)} (hS : S.ShortExact) (n : ℕ)
    (h : ∀ x : Ext (unitSh Λ c.P) ((c.ext Λ).obj S.X₃) n, x.comp (hS.map_of_exact (c.ext Λ)).extClass rfl = 0) :
    Function.Injective (hcMapU Λ c S.f (n + 1)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  let a₁ : (c.ext Λ).obj (cut Λ Set.univ S.X₁) ⟶ (c.ext Λ).obj S.X₁ := (c.ext Λ).map (cutUnivIso S.X₁).hom
  let b₁ : (c.ext Λ).obj S.X₁ ⟶ (c.ext Λ).obj (cut Λ Set.univ S.X₁) := (c.ext Λ).map (cutUnivIso S.X₁).inv
  have hab : a₁ ≫ b₁ = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  have h1 : (x.comp (Ext.mk₀ a₁) (add_zero _)).comp (Ext.mk₀ ((c.ext Λ).map S.f)) (add_zero _) = 0 := by
    have h2 := congrArg (fun y => Ext.comp y (Ext.mk₀ ((c.ext Λ).map (cutUnivIso S.X₂).hom)) (add_zero _)) hx
    rw [hcMapU_apply] at h2
    simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.zero_comp, ← Functor.map_comp,
      Category.assoc, Iso.inv_hom_id, Category.comp_id] at h2
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← Functor.map_comp]
    exact h2
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ (hS.map_of_exact (c.ext Λ)) _ h1 rfl
  have h3 : x.comp (Ext.mk₀ a₁) (add_zero _) = 0 := hy.symm.trans (h y)
  have h4 := congrArg (fun y => Ext.comp y (Ext.mk₀ b₁) (add_zero _)) h3
  simpa only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hab, Ext.comp_mk₀_id, Ext.zero_comp] using h4

end Les

section Split

end Split

end RamanujanPetersson.EtCupB

end

end


