-- Prove2me | Definitions.hex_f3.hex_d2.Def_RPLib_FX_Lisse2D_029
-- name    : RPLib_FX_Lisse2D_029
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:04:53.918919+00:00
-- url     : https://prove2.me/theorems/f3d2c1ac-af9e-5d9d-96f8-3d8b2893357b
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 029
-- statement:
--   File 029 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
--   * `S4.Def_RP_EtCompact_GenAlg`: (C2d, algebra part) The generic lift reduces to `w` and is functorial in the chart
--   * `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
--   * `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
--   * `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
--   * `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
--   * `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
--   * `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
--   * `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
--   * `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
--   * `S4.Def_RP_JacRRFam_A`: Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)
--   * `S4.Def_RP_JacRRFam_C`: Places over an arbitrary field, part C: dimensions of quotients of Dedekind domains
--   * `S4.Def_RP_JacRRFam_D`: Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients
--   * `S4.Def_RP_JacRRFam_H`: Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields
--   * `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
--   * `S4.Def_RP_JacLaw_Sch`: S4-JacLaw, file O10b: from algebraic chunk data on `R` to a `StrictChunk` on `Spec R`
--   * `S4.Def_RP_JacLaw_ShrinkA`: S4-JacLaw, file O10d-1: tools for shrinking a chunk
--   * `S4.Def_RP_JacLaw_ShrinkC`: S4-JacLaw, file O10d-3: the `AffChunk` on `S[1/u0]`
--   * `S4.Def_RP_JacComplete_CommH`: The Jacobian (unit S4-JacComplete), part `CommH` (L22: the chunk group is commutative)
--   * `S4.Def_RP_JacComplete_PicT`: The Jacobian (unit S4-JacComplete), part `PicT` (L20: transports of additivity and rigidity)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_86.hex_68.Def_RPLib_FX_Lisse2D_023
import Definitions.hex_56.hex_73.Def_RPLib_FX_Lisse2D_024
import Definitions.hex_58.hex_7b.Def_RPLib_FX_Lisse2D_025
import Definitions.hex_8b.hex_09.Def_RPLib_FX_Lisse2D_026

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 029

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
* `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
* `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
* `S4.Def_RP_EtCompact_GenAlg`: (C2d, algebra part) The generic lift reduces to `w` and is functorial in the chart
* `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
* `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
* `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
* `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
* `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
* `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
* `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
* `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
* `S4.Def_RP_JacRRFam_A`: Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)
* `S4.Def_RP_JacRRFam_C`: Places over an arbitrary field, part C: dimensions of quotients of Dedekind domains
* `S4.Def_RP_JacRRFam_D`: Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients
* `S4.Def_RP_JacRRFam_H`: Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields
* `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
* `S4.Def_RP_JacLaw_Sch`: S4-JacLaw, file O10b: from algebraic chunk data on `R` to a `StrictChunk` on `Spec R`
* `S4.Def_RP_JacLaw_ShrinkA`: S4-JacLaw, file O10d-1: tools for shrinking a chunk
* `S4.Def_RP_JacLaw_ShrinkC`: S4-JacLaw, file O10d-3: the `AffChunk` on `S[1/u0]`
* `S4.Def_RP_JacComplete_CommH`: The Jacobian (unit S4-JacComplete), part `CommH` (L22: the chunk group is commutative)
* `S4.Def_RP_JacComplete_PicT`: The Jacobian (unit S4-JacComplete), part `PicT` (L20: transports of additivity and rigidity)
-/

set_option autoImplicit false

-- ===== S3.RR_A =====
section

/-!
# Riemann-Roch, part A: the abstract repartition (adele) calculus

Weil's proof of Riemann-Roch (Stichtenoth, *Algebraic Function Fields and Codes*, ch. 1) with
repartitions whose entries lie in `F` itself (no completions).  Everything here is ABSTRACT:
a field `F` over a finite field `Fq` with a family `v : ι → Valuation F ℤᵐ⁰` of valuations
(the places) and degrees `deg : ι → ℕ`.  The axioms used are collected in `Data.Axioms`;
part C discharges them for function fields (`RamanujanPetersson.Places`).

All index bookkeeping is done with `AddSubgroup.relIndex` (unconditionally multiplicative,
`0` encodes an infinite index) and converted to `Module.finrank` only for `L(D)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.RR

/-! ### Group-theoretic index lemmas -/

section Index

end Index

/-! ### Exponential helpers -/

/-! ### Abstract data -/

namespace Data

variable {Fq F ι : Type*} [Field Fq] [Field F] [Algebra Fq F] (d : Data Fq F ι)

/-! #### Divisors -/

/-! #### Balls, adeles and Riemann-Roch spaces -/

theorem LD_mono {D E : ι →₀ ℤ} (h : D ≤ E) : d.LD D ≤ d.LD E :=
  Submodule.comap_mono (d.AD_mono h)

/-! #### Divisors of functions -/

theorem v_eq_exp {f : F} (hf : f ≠ 0) (i : ι) : d.v i f = exp (-(d.div f i)) := by
  rw [div_apply, neg_neg, exp_log ((map_ne_zero _).2 hf)]

theorem div_mul {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : d.div (f * g) = d.div f + d.div g := by
  ext i
  simp only [div_apply, Finsupp.coe_add, Pi.add_apply, map_mul]
  rw [log_mul ((map_ne_zero _).2 hf) ((map_ne_zero _).2 hg)]; ring

theorem div_inv {f : F} (hf : f ≠ 0) : d.div f⁻¹ = -d.div f := by
  have h := d.div_mul (inv_ne_zero hf) hf
  rw [inv_mul_cancel₀ hf] at h
  have h1 : d.div (1 : F) = 0 := by ext i; simp [div_apply]
  rw [h1] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-! #### The local-to-global index computation -/

/-! #### The axioms and the global index of `A(D) ⊆ A(D')` -/

variable [Fintype Fq]

variable {d}

theorem card_LD_mul {D D' : ι →₀ ℤ} (h : D ≤ D') :
    Nat.card (d.LD D) * rI (d.LD D) (d.LD D') = Nat.card (d.LD D') :=
  card_mul_rI (d.LD_mono h)

end Data

end RamanujanPetersson.RR


end

-- ===== S3.RR_B =====
section

/-!
# Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem

Abstract setting of part A (`RamanujanPetersson.RR.Data` with `Data.Axioms`).  Following
Stichtenoth ch. 1.4-1.5 (with `Fq`-dimensions and `Fq`-degrees; `ℓ 0 = [k : Fq]` for the full
constant field `k`, so the classical statements are the case `ℓ 0 = 1`):

* `ell_eq_zero_of_degD_neg`, `defect_le` (Riemann's bound), `gamma = max_D (deg D - ℓ D)`;
* `rI_adeles`: `[A : A(D) + F] = q ^ iota D` with `iota D = ℓ D - deg D + γ`; `genus = iota 0`;
* Weil differentials `Omega D` (linear forms on the adeles vanishing on `A(D) + F`), the `F`-action
  `wsmul`, `finrank_Omega : dim Ω(D) = iota D`, one-dimensionality over `F`
  (`exists_eq_wsmul`, `exists_weilDiff_ne_zero`), the divisor of a differential (`exists_divisor`);
* `riemannRoch`: `ℓ D - ℓ (W - D) = deg D + ℓ 0 - g` for a canonical divisor `W`, and the
  corollaries `ell_canonical`, `degD_canonical`, `ell_eq_of_large_degD`, `ell_le_degD_add`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.RR

namespace Data

section General

variable {Fq F ι : Type*} [Field Fq] [Field F] [Algebra Fq F] (d : Data Fq F ι)

/-! ### Definitions -/

/-- Every adele lies in some `A(E)`. -/
theorem exists_AD_of_mem_adeles {α : ι → F} (hα : α ∈ d.adeles) : ∃ E : ι →₀ ℤ, α ∈ d.AD E := by
  classical
  refine ⟨Finsupp.ofSupportFinite (fun i => if 1 < d.v i (α i) then log (d.v i (α i)) else 0) ?_, ?_⟩
  · refine (d.mem_adeles.1 hα).subset fun i hi => ?_
    by_contra h
    exact hi (if_neg h)
  · rw [mem_AD]
    intro i
    rw [Finsupp.ofSupportFinite_coe]
    split_ifs with h
    · rw [exp_log (zero_lt_one.trans h).ne']
    · rw [exp_zero]; exact not_lt.1 h

/-! ### Weil differentials -/

theorem mem_Omega {D : ι →₀ ℤ} {ω : Module.Dual Fq d.adeles} :
    ω ∈ d.Omega D ↔ ∀ α : d.adeles, (α : ι → F) ∈ d.AD D ⊔ d.Fs → ω α = 0 := by
  simp [Omega, Submodule.mem_dualAnnihilator]

/-- `W` is a canonical divisor: the divisor of a nonzero Weil differential. -/
def IsCanonical (W : ι →₀ ℤ) : Prop :=
  ∃ ω : Module.Dual Fq d.adeles, ω ≠ 0 ∧ ∀ D, ω ∈ d.Omega D ↔ D ≤ W

theorem Omega_anti {D D' : ι →₀ ℤ} (h : D ≤ D') : d.Omega D' ≤ d.Omega D := fun ω hω =>
  d.mem_Omega.2 fun α hα => d.mem_Omega.1 hω α (sup_le_sup_right (d.AD_mono h) _ hα)

theorem Omega_sup (D1 D2 : ι →₀ ℤ) : d.Omega (D1 ⊔ D2) = d.Omega D1 ⊓ d.Omega D2 := by
  apply le_antisymm
  · exact le_inf (d.Omega_anti le_sup_left) (d.Omega_anti le_sup_right)
  · rintro ω ⟨h1, h2⟩
    rw [SetLike.mem_coe, mem_Omega] at h1 h2
    rw [mem_Omega]
    intro α hα
    rw [AD_sup, sup_sup_distrib_right] at hα
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hα
    have ha' : a ∈ d.adeles := sup_le (d.AD_le_adeles _) d.Fs_le_adeles ha
    have hb' : b ∈ d.adeles := sup_le (d.AD_le_adeles _) d.Fs_le_adeles hb
    have : α = ⟨a, ha'⟩ + ⟨b, hb'⟩ := Subtype.ext hab.symm
    rw [this, map_add, h1 _ ha, h2 _ hb, add_zero]

theorem mul_mem_AD {x : F} (hx : x ≠ 0) {D : ι →₀ ℤ} {α : ι → F} (hα : α ∈ d.AD D) :
    (fun i => x * α i) ∈ d.AD (D - d.div x) := by
  rw [mem_AD] at hα ⊢
  intro i
  rw [map_mul, d.v_eq_exp hx, exp_mul_le_exp_iff]
  simpa using hα i

theorem mul_mem_AD_sup_Fs {x : F} (hx : x ≠ 0) {D : ι →₀ ℤ} {β : ι → F} (hβ : β ∈ d.AD D ⊔ d.Fs) :
    (fun i => x * β i) ∈ d.AD (D - d.div x) ⊔ d.Fs := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hβ
  obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 hb
  refine Submodule.mem_sup.2 ⟨_, d.mul_mem_AD hx ha, d.const (x * f), LinearMap.mem_range_self _ _, ?_⟩
  funext i; simp [mul_add]

end General

/-! ### Results under the axioms -/

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-! ### The Riemann-Roch theorem -/

end Data

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_EtCompact_ResFld =====
section

/-!
# S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure

`B = integralClosure A Ω` for a field `Ω`, `𝔓` a prime of `B`, and `κ` an algebraically closed field with
`A → κ` onto and kernel `𝔓 ∩ A` (the geometric point of a closed point with algebraically closed residue field).
* `algebraMap_quot_surjective`: `A → B ⧸ 𝔓` is onto; `quotEquiv : κ ≃ₐ[A] B ⧸ 𝔓`.
* `galB_sub_mem`: an automorphism preserving `𝔓` acts trivially modulo `𝔓` (decomposition = inertia).
* `genLift P hκ hker w̄ : P.Ring →ₐ[A] Ω`: the lift of a `κ`-point of a standard etale algebra (C1 + C2a), with
  `genLift_fixed` (fixed by the decomposition group of `𝔓`) and `genLift_unique`.
* `exists_prime_over`: lying over for `A ⊆ Ω`.
-/

set_option autoImplicit false

universe u

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

variable {A : Type u} {Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]
variable (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime]

variable {κ : Type u} [Field κ] [Algebra A κ]

variable (P : StandardEtalePair A)

/-- The generic lift at `𝔓` of a `κ`-point `w` of a standard etale algebra. -/
def genLift [IsSepClosed Ω] [IsAlgClosed κ] (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω)))
    (w : P.Ring →ₐ[A] κ) : P.Ring →ₐ[A] Ω :=
  specLift 𝔓 P ((quotEquiv 𝔓 hκ hker).toAlgHom.comp w)

/-- The generic lift sends `X` into `B`, to a lift of `w X`. -/
theorem genLift_X [IsSepClosed Ω] [IsAlgClosed κ] (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω)))
    (w : P.Ring →ₐ[A] κ) :
    ∃ x : integralClosure A Ω, (x : Ω) = genLift 𝔓 P hκ hker w P.X ∧
      Ideal.Quotient.mk 𝔓 x = quotEquiv 𝔓 hκ hker (w P.X) :=
  ⟨specLiftX 𝔓 P _, (specLift_X 𝔓 P _).symm, (specLiftX_spec 𝔓 P _).2⟩

/-- Uniqueness of the generic lift. -/
theorem genLift_unique [IsSepClosed Ω] [IsAlgClosed κ] (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω)))
    (w : P.Ring →ₐ[A] κ) (ψ : P.Ring →ₐ[A] Ω) (x : integralClosure A Ω) (hx : (x : Ω) = ψ P.X)
    (hxw : Ideal.Quotient.mk 𝔓 x = quotEquiv 𝔓 hκ hker (w P.X)) : ψ = genLift 𝔓 P hκ hker w :=
  specLift_unique 𝔓 P _ ψ x hx hxw

/-- HEADLINE (C2a, Galois): the decomposition group of `𝔓` fixes the generic lift. -/
theorem genLift_fixed [IsSepClosed Ω] [IsAlgClosed κ] (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω)))
    (w : P.Ring →ₐ[A] κ) (σ : Ω ≃ₐ[A] Ω) (hσ : ∀ b, b ∈ 𝔓 → galB σ b ∈ 𝔓) :
    (σ : Ω →ₐ[A] Ω).comp (genLift 𝔓 P hκ hker w) = genLift 𝔓 P hκ hker w :=
  specLift_fixed 𝔓 P _ σ (galB_sub_mem 𝔓 (algebraMap_quot_surjective 𝔓 hκ hker.le) σ hσ)

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_GenAlg =====
section

/-!
# (C2d, algebra part) The generic lift reduces to `w` and is functorial in the chart

`genLift_reduce`: whenever the generic lift of `w` sends `z` into `B = integralClosure A Ω`, the
reduction mod `𝔓` is `w z` (transported by `quotEquiv`).
`genLift_comp`: for an `A`-algebra map `φ : P₁.Ring → P₃.Ring` of standard etale algebras,
`genLift (w₃ ∘ φ) = genLift w₃ ∘ φ`.
-/

set_option autoImplicit false

universe u

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

variable {A : Type u} {Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]
variable (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime]
variable {κ : Type u} [Field κ] [Algebra A κ]

/-- (C2d-i) The generic lift reduces to `w` mod `𝔓` wherever it is integral. -/
theorem genLift_reduce [IsSepClosed Ω] [IsAlgClosed κ] (P : StandardEtalePair A)
    (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω)))
    (w : P.Ring →ₐ[A] κ) (z : P.Ring) (y : integralClosure A Ω)
    (hy : (y : Ω) = genLift 𝔓 P hκ hker w z) :
    Ideal.Quotient.mk 𝔓 y = quotEquiv 𝔓 hκ hker (w z) := by
  obtain ⟨p, n, hp⟩ := (selfPres P).exists_mul_aeval_x_g_pow_eq_aeval_x z
  have hp' : z * aeval P.X P.g ^ n = aeval P.X p := hp
  obtain ⟨x, hx, hxw⟩ := genLift_X 𝔓 P hκ hker w
  let Φ : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓 := (quotEquiv 𝔓 hκ hker).toAlgHom.comp w
  let M : integralClosure A Ω →ₐ[A] integralClosure A Ω ⧸ 𝔓 := Ideal.Quotient.mkₐ A 𝔓
  have hMx : M x = Φ P.X := hxw
  have key : ∀ q : A[X], M (aeval x q) = Φ (aeval P.X q) := fun q => by
    rw [← Polynomial.aeval_algHom_apply M, ← Polynomial.aeval_algHom_apply Φ, hMx]
  have hcoe : ∀ q : A[X], ((aeval x q : integralClosure A Ω) : Ω) =
      genLift 𝔓 P hκ hker w (aeval P.X q) := fun q => by
    rw [coe_aeval, hx, Polynomial.aeval_algHom_apply]
  have hB : y * aeval x P.g ^ n = aeval x p := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hy, hcoe, hcoe, ← map_pow, ← map_mul, hp']
  have hu : IsUnit (Φ (aeval P.X P.g)) :=
    (IsUnit.of_mul_eq_one _ P.aeval_X_g_mul_mk_X).map Φ
  have h2 : M y * Φ (aeval P.X P.g) ^ n = Φ z * Φ (aeval P.X P.g) ^ n :=
    calc M y * Φ (aeval P.X P.g) ^ n = M (y * aeval x P.g ^ n) := by
          rw [map_mul, map_pow, key]
      _ = Φ (z * aeval P.X P.g ^ n) := by rw [hB, key, hp']
      _ = Φ z * Φ (aeval P.X P.g) ^ n := by rw [map_mul, map_pow]
  exact (hu.pow n).mul_left_inj.mp h2

/-- (C2d-ii) The generic lift is functorial in the standard chart. -/
theorem genLift_comp [IsSepClosed Ω] [IsAlgClosed κ] (P₁ P₃ : StandardEtalePair A)
    (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω)))
    (φ : P₁.Ring →ₐ[A] P₃.Ring) (w₃ : P₃.Ring →ₐ[A] κ) :
    (genLift 𝔓 P₃ hκ hker w₃).comp φ = genLift 𝔓 P₁ hκ hker (w₃.comp φ) := by
  have hint : IsIntegral A (genLift 𝔓 P₃ hκ hker w₃ (φ P₁.X)) :=
    isIntegral_of_root P₁.monic_f (P₁.hasMap_X.map ((genLift 𝔓 P₃ hκ hker w₃).comp φ)).1
  exact genLift_unique 𝔓 P₁ hκ hker _ _ ⟨_, mem_ic hint⟩ rfl
    (genLift_reduce 𝔓 P₃ hκ hker w₃ (φ P₁.X) ⟨_, mem_ic hint⟩ rfl)

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_GenSp =====
section

/-!
# (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points

`R` a ring, `t` a point of `Spec R` with `Om t` algebraically closed and `chi t : R → Om t` surjective (a closed
point over `k = k̄`), `Ω` a separably closed `R`-field, `𝔓` a prime of the integral closure of `R` in `Ω` over
`ker (chi t)`.

* `ResPt.psi_map`: `psi` is natural in the etale neighbourhood;
* `chartHom k`: the `R`-algebra map of a morphism `k : specE P₄ ⟶ specE P` of standard charts (`map_chartHom`);
* `gl t 𝔓 hκ hker P a'`: the generic lift `P.Ring →ₐ[R] Ω` of a fibre point `a'` of `specE R P.Ring`;
* `gl_map`: `gl` is natural along maps of standard charts; `gl_indep`: the induced `Spec Ω ⟶ W` does not depend
  on the standard chart;
* `genL W a : Spec Ω ⟶ W.left` (any chart computes it: `genL_eq`), natural in `W` (`genL_map`);
* for a geometric point `s` with `s.pt = Spec (algebraMap R s.Ω)` (`genL_w`): `spNat` the natural transformation
  `(geomPtAt t).point.fiber ⟶ s.point.fiber` and `spHom : s.point ⟶ (geomPtAt t).point`, the morphism of points
  whose `sheafFiber` is the specialization map `F_t̄ → F_s` (`spNat_left`: the lift of `a` is `genL W a`).
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.ResPt

open RamanujanPetersson.EtSheaves

end RamanujanPetersson.EtCompact.ResPt

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))

section Chart

end Chart

section Lift

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra R Ω] (𝔓 : Ideal (integralClosure R Ω)) [𝔓.IsPrime]
  [IsAlgClosed (Om t)] (hκ : Function.Surjective (chi t).hom)
  (hker : RingHom.ker (chi t).hom = 𝔓.comap (algebraMap R (integralClosure R Ω)))

/-- The generic lift `P.Ring →ₐ[R] Ω` of a fibre point of a standard chart. -/
def gl (P : StandardEtalePair R) (a' : (geomPtAt t).point.fiber.obj (specE R P.Ring)) : P.Ring →ₐ[R] Ω :=
  letI := (chi t).hom.toAlgebra
  genLift 𝔓 P hκ hker (psiS t P a')

/-- (C2d-iii-b) `gl` is natural along maps of standard charts. -/
theorem gl_map (P P₄ : StandardEtalePair R) (k : specE R P₄.Ring ⟶ specE R P.Ring)
    (a₄ : (geomPtAt t).point.fiber.obj (specE R P₄.Ring)) :
    Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P₄ a₄).toRingHom) ≫ k.left =
      Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P ((geomPtAt t).point.fiber.map k a₄)).toRingHom) := by
  let _ : Algebra R (Om t) := (chi t).hom.toAlgebra
  have hg : (gl t 𝔓 hκ hker P₄ a₄).comp (chartHom k) =
      gl t 𝔓 hκ hker P ((geomPtAt t).point.fiber.map k a₄) :=
    (genLift_comp 𝔓 P P₄ hκ hker (chartHom k) (psiS t P₄ a₄)).trans
      (congrArg (genLift 𝔓 P hκ hker) (AlgHom.ext fun c => (psiS_map t P P₄ k a₄ c).symm))
  rw [← hg]
  refine Eq.trans ?_ (Spec.map_comp (CommRingCat.ofHom (chartHom k).toRingHom)
    (CommRingCat.ofHom (gl t 𝔓 hκ hker P₄ a₄).toRingHom)).symm
  exact congrArg (Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P₄ a₄).toRingHom) ≫ ·) (map_chartHom k).symm

/-- (C2d-iii-b) Chart independence: two standard charts of `(W, a)` give the same `Spec Ω ⟶ W`. -/
theorem gl_indep (W : (Spec (CommRingCat.of R)).Etale) (a : (geomPtAt t).point.fiber.obj W)
    (P₁ P₂ : StandardEtalePair R) (g₁ : specE R P₁.Ring ⟶ W) (g₂ : specE R P₂.Ring ⟶ W)
    (a₁ : (geomPtAt t).point.fiber.obj (specE R P₁.Ring)) (a₂ : (geomPtAt t).point.fiber.obj (specE R P₂.Ring))
    (h₁ : (geomPtAt t).point.fiber.map g₁ a₁ = a) (h₂ : (geomPtAt t).point.fiber.map g₂ a₂ = a) :
    Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P₁ a₁).toRingHom) ≫ g₁.left =
      Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P₂ a₂).toRingHom) ≫ g₂.left := by
  obtain ⟨⟨V₄, b⟩, u₁, u₂, hu⟩ := IsCofiltered.cospan
    (CategoryOfElements.homMk (⟨specE R P₁.Ring, a₁⟩ : (geomPtAt t).point.fiber.Elements) ⟨W, a⟩ g₁ h₁)
    (CategoryOfElements.homMk (⟨specE R P₂.Ring, a₂⟩ : (geomPtAt t).point.fiber.Elements) ⟨W, a⟩ g₂ h₂)
  have hu' : u₁.val ≫ g₁ = u₂.val ≫ g₂ := congrArg Subtype.val hu
  obtain ⟨P₄, g₄, a₄, h₄⟩ := exists_std t V₄ b
  have e₁ : (geomPtAt t).point.fiber.map (g₄ ≫ u₁.val) a₄ = a₁ := by
    rw [Functor.map_comp_apply, h₄]; exact u₁.property
  have e₂ : (geomPtAt t).point.fiber.map (g₄ ≫ u₂.val) a₄ = a₂ := by
    rw [Functor.map_comp_apply, h₄]; exact u₂.property
  have k₁ := gl_map t 𝔓 hκ hker P₁ P₄ (g₄ ≫ u₁.val) a₄
  have k₂ := gl_map t 𝔓 hκ hker P₂ P₄ (g₄ ≫ u₂.val) a₄
  rw [e₁] at k₁
  rw [e₂] at k₂
  have hL : (g₄ ≫ u₁.val).left ≫ g₁.left = (g₄ ≫ u₂.val).left ≫ g₂.left :=
    calc (g₄ ≫ u₁.val).left ≫ g₁.left = ((g₄ ≫ u₁.val) ≫ g₁).left := rfl
      _ = (g₄ ≫ u₁.val ≫ g₁).left := by rw [Category.assoc]
      _ = (g₄ ≫ u₂.val ≫ g₂).left := by rw [hu']
      _ = ((g₄ ≫ u₂.val) ≫ g₂).left := by rw [Category.assoc]
      _ = (g₄ ≫ u₂.val).left ≫ g₂.left := rfl
  refine (congrArg (· ≫ g₁.left) k₁.symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ g₂.left) k₂)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P₄ a₄).toRingHom) ≫ ·) hL

/-- (C2d-iv) The generic lift `Spec Ω ⟶ W` of a fibre point `a` of `geomPtAt t` over `W`. -/
def genL (W : (Spec (CommRingCat.of R)).Etale) (a : (geomPtAt t).point.fiber.obj W) :
    Spec (CommRingCat.of Ω) ⟶ W.left :=
  Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker (exists_std t W a).choose
    (exists_std t W a).choose_spec.choose_spec.choose).toRingHom) ≫ (exists_std t W a).choose_spec.choose.left

/-- Any standard chart computes `genL`. -/
theorem genL_eq (W : (Spec (CommRingCat.of R)).Etale) (a : (geomPtAt t).point.fiber.obj W)
    (P : StandardEtalePair R) (g : specE R P.Ring ⟶ W) (a' : (geomPtAt t).point.fiber.obj (specE R P.Ring))
    (h : (geomPtAt t).point.fiber.map g a' = a) :
    genL t 𝔓 hκ hker W a = Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P a').toRingHom) ≫ g.left :=
  gl_indep t 𝔓 hκ hker W a _ P _ g _ a' (exists_std t W a).choose_spec.choose_spec.choose_spec h

/-- `genL` is natural in `W`. -/
theorem genL_map {W W' : (Spec (CommRingCat.of R)).Etale} (f : W ⟶ W') (a : (geomPtAt t).point.fiber.obj W) :
    genL t 𝔓 hκ hker W' ((geomPtAt t).point.fiber.map f a) = genL t 𝔓 hκ hker W a ≫ f.left := by
  obtain ⟨P, g, a', h⟩ := exists_std t W a
  have h' : (geomPtAt t).point.fiber.map (g ≫ f) a' = (geomPtAt t).point.fiber.map f a := by
    rw [Functor.map_comp_apply, h]
  rw [genL_eq t 𝔓 hκ hker W a P g a' h, genL_eq t 𝔓 hκ hker W' _ P (g ≫ f) a' h']
  exact (Category.assoc _ _ _).symm

end Lift

section Sp

variable (s : GeomPt (Spec (CommRingCat.of R))) [Algebra R s.Ω] (𝔓 : Ideal (integralClosure R s.Ω)) [𝔓.IsPrime]
  [IsAlgClosed (Om t)] (hκ : Function.Surjective (chi t).hom)
  (hker : RingHom.ker (chi t).hom = 𝔓.comap (algebraMap R (integralClosure R s.Ω)))

/-- The generic lift lies over `s`. -/
theorem genL_w (hs : s.pt = Spec.map (CommRingCat.ofHom (algebraMap R s.Ω)))
    (W : (Spec (CommRingCat.of R)).Etale) (a : (geomPtAt t).point.fiber.obj W) :
    genL t 𝔓 hκ hker W a ≫ W.hom = s.pt := by
  obtain ⟨P, g, a', h⟩ := exists_std t W a
  refine (congrArg (· ≫ W.hom) (genL_eq t 𝔓 hκ hker W a P g a' h)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P a').toRingHom) ≫ ·)
    (MorphismProperty.Over.w g)).trans ?_
  refine Eq.trans ?_ hs.symm
  exact (Spec.map_comp (CommRingCat.ofHom (algebraMap R P.Ring))
    (CommRingCat.ofHom (gl t 𝔓 hκ hker P a').toRingHom)).symm.trans
    (congrArg (fun f => Spec.map (CommRingCat.ofHom f))
      (RingHom.ext fun r => (gl t 𝔓 hκ hker P a').commutes r :
        (gl t 𝔓 hκ hker P a').toRingHom.comp (algebraMap R P.Ring) = algebraMap R s.Ω))

/-- (C2d-iv) The specialization map of fibre functors `(W, a) ↦ genL W a`. -/
def spNat (hs : s.pt = Spec.map (CommRingCat.ofHom (algebraMap R s.Ω))) :
    (geomPtAt t).point.fiber ⟶ s.point.fiber where
  app W := TypeCat.ofHom fun a => (Over.homMk (genL t 𝔓 hκ hker W a) (genL_w t s 𝔓 hκ hker hs W a) :
    CategoryTheory.Over.mk s.pt ⟶ (Scheme.Etale.forget _).obj W)
  naturality W W' f := by
    ext a
    exact fiber_ext s (genL_map t 𝔓 hκ hker f a)

theorem spNat_left (hs : s.pt = Spec.map (CommRingCat.ofHom (algebraMap R s.Ω)))
    (W : (Spec (CommRingCat.of R)).Etale) (a : (geomPtAt t).point.fiber.obj W) :
    (s.liftOf ((spNat t s 𝔓 hκ hker hs).app W a)).left = genL t 𝔓 hκ hker W a :=
  rfl

/-- (C2d-iv) The specialization morphism of points `s ⟶ t̄`; its `sheafFiber` is the map of stalks `F_t̄ → F_s`. -/
def spHom (hs : s.pt = Spec.map (CommRingCat.ofHom (algebraMap R s.Ω))) : s.point ⟶ (geomPtAt t).point :=
  ⟨spNat t s 𝔓 hκ hker hs⟩

end Sp

end RamanujanPetersson.EtCompact.GenPt

end

end

-- ===== S4.Def_RP_EtCompact_SpGerm =====
section

/-!
# S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance

Generic part (any `R`, any point `t` with `Om t` algebraically closed, `s` a geometric point over `Spec R` with
`s.pt = Spec (algebraMap R s.Ω)`, `𝔓` a prime of `integralClosure R s.Ω` over `t`):

* `gl_fixed`, `genL_fixed`: an `R`-automorphism `σ` of `Ω` with `σ 𝔓 ⊆ 𝔓` fixes the generic lifts;
* `tau_w`: `Spec σ` is an automorphism of `s` over `Spec R`;
* `autHom_spHom`: `autHom (Spec σ) ≫ spHom = spHom` for such `σ`;
* `sheafFiber_spHom_fixed`: so the specialization map of stalks `F_t̄ → F_s` lands in the `σ`-invariants.

Instance (`A` a domain of finite type over `k = k̄`, `t` closed): `genS A = x̄0 ≫ gen A`, a prime `PP A t` over `t`,
`spT : genS ⟶ t̄` and `spEta : η̄ ⟶ t̄` (through `GPtIso.ptIso`), whose `sheafFiber` is `F_t̄ → F_η̄`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

section Fix

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra R Ω] (𝔓 : Ideal (integralClosure R Ω)) [𝔓.IsPrime]
  [IsAlgClosed (Om t)] (hκ : Function.Surjective (chi t).hom)
  (hker : RingHom.ker (chi t).hom = 𝔓.comap (algebraMap R (integralClosure R Ω)))

/-- An automorphism preserving `𝔓` fixes the generic lift of a standard chart. -/
theorem gl_fixed (σ : Ω ≃ₐ[R] Ω) (hσ : ∀ b, b ∈ 𝔓 → galB σ b ∈ 𝔓) (P : StandardEtalePair R)
    (a' : (geomPtAt t).point.fiber.obj (specE R P.Ring)) :
    Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P a').toRingHom) =
      Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P a').toRingHom) := by
  let _ : Algebra R (Om t) := (chi t).hom.toAlgebra
  have h := genLift_fixed 𝔓 P hκ hker (psiS t P a') σ hσ
  have h2 : CommRingCat.ofHom (gl t 𝔓 hκ hker P a').toRingHom ≫ CommRingCat.ofHom (σ : Ω →+* Ω) =
      CommRingCat.ofHom (gl t 𝔓 hκ hker P a').toRingHom := by
    ext x
    exact DFunLike.congr_fun h x
  exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map h2)

/-- An automorphism preserving `𝔓` fixes every generic lift `genL W a`. -/
theorem genL_fixed (σ : Ω ≃ₐ[R] Ω) (hσ : ∀ b, b ∈ 𝔓 → galB σ b ∈ 𝔓) (W : (Spec (CommRingCat.of R)).Etale)
    (a : (geomPtAt t).point.fiber.obj W) :
    Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ genL t 𝔓 hκ hker W a = genL t 𝔓 hκ hker W a := by
  obtain ⟨P, g, a', h⟩ := exists_std t W a
  refine (congrArg (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ ·) (genL_eq t 𝔓 hκ hker W a P g a' h)).trans ?_
  refine Eq.trans ?_ (genL_eq t 𝔓 hκ hker W a P g a' h).symm
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.left) (gl_fixed t 𝔓 hκ hker σ hσ P a'))

end Fix

section SpFix

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))
variable (s : GeomPt (Spec (CommRingCat.of R))) [Algebra R s.Ω] (𝔓 : Ideal (integralClosure R s.Ω)) [𝔓.IsPrime]
  [IsAlgClosed (Om t)] (hκ : Function.Surjective (chi t).hom)
  (hker : RingHom.ker (chi t).hom = 𝔓.comap (algebraMap R (integralClosure R s.Ω)))
  (hs : s.pt = Spec.map (CommRingCat.ofHom (algebraMap R s.Ω)))

/-- **Inertia fixes the specialization morphism**: `Spec σ ≫ (s ⟶ t̄) = (s ⟶ t̄)` when `σ 𝔓 ⊆ 𝔓`. -/
theorem autHom_spHom (σ : s.Ω ≃ₐ[R] s.Ω) (hσ : ∀ b, b ∈ 𝔓 → galB σ b ∈ 𝔓) :
    s.autHom (Spec.map (CommRingCat.ofHom (σ : s.Ω →+* s.Ω))) (tau_w s hs σ) ≫ spHom t s 𝔓 hκ hker hs =
      spHom t s 𝔓 hκ hker hs := by
  apply GrothendieckTopology.Point.hom_ext
  ext W a
  exact fiber_ext s (genL_fixed t 𝔓 hκ hker σ hσ W a)

end SpFix

section Inst

open RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

/-- **The specialization morphism** `genS A ⟶ t̄` (stalk map `F_t̄ → F_{genS}`). -/
def spT : (genS A).point ⟶ (geomPtAt t).point :=
  haveI := isAlgClosed_Om k A t ht
  spHom t (genS A) (PP A t) (chi_surjective k A t ht) (PP_ker A t) (genS_pt A)

/-- **The specialization morphism** `η̄ ⟶ t̄`; its `sheafFiber` is the specialization map `F_t̄ → F_η̄`. -/
def spEta : (geomPtAt (GenBr.genPt A)).point ⟶ (geomPtAt t).point :=
  etaS A ≫ spT k A t ht

/-- `spT` is fixed by every `A`-automorphism of `Ω` preserving `PP A t`. -/
theorem autHom_spT (σ : (genS A).Ω ≃ₐ[A] (genS A).Ω) (hσ : ∀ b, b ∈ PP A t → galB σ b ∈ PP A t) :
    (genS A).autHom (Spec.map (CommRingCat.ofHom (σ : (genS A).Ω →+* (genS A).Ω))) (tau_w (genS A) (genS_pt A) σ) ≫
      spT k A t ht = spT k A t ht :=
  haveI := isAlgClosed_Om k A t ht
  autHom_spHom t (genS A) (PP A t) (chi_surjective k A t ht) (PP_ker A t) (genS_pt A) σ hσ

end Inst

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_SpInv =====
section

/-!
# S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`

* `sepE A : Ω_η ≃+* Ω_genS`: the `IsSepClosure.equiv` underlying `etaS` (`eS_inv_left`).
* `conj A σ : Ω_genS ≃ₐ[A] Ω_genS` for `σ ∈ Gal(Ω_η/κ(η))`, `conjHom` (a group homomorphism).
* `stabPP A t`: the stabilizer of the prime `PP A t` over `t`; `II A t := (stabPP A t).comap (conjHom A)`.
* `autHom_etaS`: conjugation across `etaS`; `autHom_spEta`; **`sheafFiber_spEta_fixed`**, `galRep_spEta`:
  the image of the specialization map `F_t̄ → F_η̄` is fixed by `galRep σ` for every `σ ∈ II A t`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

section Conj

end Conj

section Stab

end Stab

section Main

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

theorem autHom_spEta (σ : Gal (GenBr.genPt A)) (hσ : σ ∈ II A t) :
    (geomPtAt (GenBr.genPt A)).autHom (galSpec (GenBr.genPt A) σ) (galSpec_comp (GenBr.genPt A) σ) ≫
      spEta k A t ht = spEta k A t ht := by
  have h1 := autHom_spT k A t ht (conj A σ) (fun b hb => ((mem_II A t σ).1 hσ b).2 hb)
  show _ ≫ etaS A ≫ spT k A t ht = etaS A ≫ spT k A t ht
  rw [← Category.assoc, autHom_etaS, Category.assoc, h1]

/-- **C2 part 2**: the specialization map `F_t̄ → F_η̄` lands in the invariants of the inertia group `II A t`. -/
theorem sheafFiber_spEta_fixed (Λ : Type) [CommRing Λ] (σ : Gal (GenBr.genPt A)) (hσ : σ ∈ II A t) :
    GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht) ≫
        (geomPtAt (GenBr.genPt A)).stalkAut Λ (galSpec (GenBr.genPt A) σ) (galSpec_comp (GenBr.genPt A) σ) =
      GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht) :=
  (GrothendieckTopology.Point.Hom.sheafFiber_comp _ _).symm.trans
    (congrArg (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)) (autHom_spEta k A t ht σ hσ))

/-- Element form: `galRep σ` fixes every specialized germ, for `σ ∈ II A t`. -/
theorem galRep_spEta (Λ : Type) [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A))) (σ : Gal (GenBr.genPt A))
    (hσ : σ ∈ II A t) (x : ((geomPtAt t).stalkF Λ).obj F) :
    galRep Λ F (GenBr.genPt A) σ
        (((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).app F).hom x) =
      ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).app F).hom x :=
  congrArg (fun f => (f.app F).hom x) (sheafFiber_spEta_fixed k A t ht Λ σ hσ)

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_SpInj =====
section

/-!
# S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective

`j : U ⟶ Spec A` an open immersion (`U` nonempty), `G` a locally constant sheaf on `U`.

* `openPtIso j u0 : (geomPtAt (j u0)).point ≅ comapPt j (geomPtAt u0)` (residue fields agree along `j`).
* **`push_eq_zero`**: a section of `j_* G` over `W` whose germs at all lifts of `geomPtAt (j u0)` vanish is zero
  (`u0` generic in `U`): through `pushFib` these are germs of `G` at lifts of `geomPtAt u0`, then
  `GenUniq.eq_zero_of_germ`.
* `exists_gen_open`: the generic point of `Spec A` is `j u0` for a generic point `u0` of `U`.
* `exists_chart_lift` (chart with one generic prime + lifted fibre point), `spEta_nat` (naturality of `spEta` on
  fibre points), `germ_spEta_restr`, `restr_zero_of_uniq`, `exists_restr_zero`.
* **`spEta_injective`**: a germ `y` at `(W, a)` with zero specialized germ: shrink `W` to a chart with one generic
  point (`Chart.exists_chart`); all lifts of `η̄` through it are one `Gal(η)`-orbit (`exists_galAct_eq_of_pt`), so all
  generic germs vanish (`Trans.galRep_germ`), so `y = 0` there (`push_eq_zero`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GPtIso

section Push

end Push

section Orbit

end Orbit

section Main

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]

omit [IsIntegrallyClosed A] [IsNoetherianRing A] in
/-- The specialization map on germs: the germ at `(W, a)` goes to the germ at `(W, spEta a)`. -/
theorem spEta_germ {Λ : Type} [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A))) (W : (Spec (CommRingCat.of A)).Etale)
    (a : (geomPtAt t).point.fiber.obj W) (y : F.obj.obj (op W)) :
    ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).app F).hom
        (((geomPtAt t).point.toPresheafFiber W a F.obj).hom y) =
      ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber W ((spEta k A t ht).hom.app W a) F.obj).hom y := by
  have e1 : (geomPtAt t).point.toPresheafFiber W a F.obj ≫
      (GrothendieckTopology.Point.Hom.presheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).app F.obj =
      (geomPtAt (GenBr.genPt A)).point.toPresheafFiber W ((spEta k A t ht).hom.app W a) F.obj := by
    simp only [GrothendieckTopology.Point.Hom.presheafFiber_app,
      GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]
  exact congrArg (fun φ => φ.hom y) e1

omit [IsIntegrallyClosed A] [IsNoetherianRing A] in
/-- Naturality of the specialization map on fibre points. -/
theorem spEta_nat {V T : (Spec (CommRingCat.of A)).Etale} (g : V ⟶ T) (b : (geomPtAt t).point.fiber.obj V) :
    (geomPtAt (GenBr.genPt A)).point.fiber.map g ((spEta k A t ht).hom.app V b) =
      (spEta k A t ht).hom.app T ((geomPtAt t).point.fiber.map g b) := by
  have h := ConcreteCategory.congr_hom ((spEta k A t ht).hom.naturality g) b
  simp only [CategoryTheory.comp_apply] at h
  exact h.symm

omit [IsIntegrallyClosed A] [IsNoetherianRing A] in
/-- Restricting a section with vanishing specialized germ. -/
theorem germ_spEta_restr {Λ : Type} [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A)))
    {V T : (Spec (CommRingCat.of A)).Etale} (g : V ⟶ T) (b : (geomPtAt t).point.fiber.obj V) (y : F.obj.obj (op T))
    (h0 : ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber T
      ((spEta k A t ht).hom.app T ((geomPtAt t).point.fiber.map g b)) F.obj).hom y = 0) :
    ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber V ((spEta k A t ht).hom.app V b) F.obj).hom
      ((F.obj.map g.op).hom y) = 0 :=
  (Cech.germ_map F g (GenBr.genPt A) _ y).trans
    ((congrArg (fun z => ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber T z F.obj).hom y)
      (spEta_nat k A t ht g b)).trans h0)

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_SepNbd =====
section

/-!
# S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element

`A` an integrally closed domain, `K` its fraction field, `Ω ⊇ K` separably closed and separable over `K`,
`B = integralClosure A Ω`, `P` a prime of `B`, `x ∈ P` such that every conjugate `y ≠ x` of `x` lies outside `P`.

* `SepNbd.deriv_notMem`: `f'(x) ∉ P` for `f = minpoly A x` (`f' (x) = ∏ (x - y)` over the other roots).
* `SepNbd.sepPair x`: the standard etale pair `(f, f')`.
* `GenPt.sepPt`: the fibre point `X ↦ x mod 𝔓` of `geomPtAt t` over `Spec (sepPair x).Ring`; `gl_sepPt_X`: its
  generic lift sends `X ↦ x`; `fix_of_genL`: an automorphism fixing the generic lift fixes `x`.
* `GenPt.conj_surj`: every `κ0 A`-automorphism of `Ω_genS` is a `conj σ`.
* **`GenPt.exists_sepNbd`** (C4c): for `m` in the generic stalk fixed by `II A t`, a standard etale neighbourhood
  `(specE A (sepPair x).Ring, sepPtA x hd)` of `t̄` whose specialized generic point `b` has `Stab(b) ⊆ Stab(m)`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SepNbd

open RamanujanPetersson.EtCompact.SpecLift

section Alg

end Alg

end RamanujanPetersson.EtCompact.SepNbd

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.SepNbd RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.EtCompact.GPtIso

section Nbd

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra R Ω] (𝔓 : Ideal (integralClosure R Ω)) [𝔓.IsPrime]
  [IsAlgClosed (Om t)] (hκ : Function.Surjective (chi t).hom)
  (hker : RingHom.ker (chi t).hom = 𝔓.comap (algebraMap R (integralClosure R Ω)))

omit [IsSepClosed Ω] in
theorem sepW_comm (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓) :
    CommRingCat.ofHom (algebraMap R (sepPair x).Ring) ≫
      CommRingCat.ofHom (sepW t 𝔓 hκ hker x hd) = chi t :=
  CommRingCat.hom_ext (RingHom.ext fun r => by
    let _ : Algebra R (Om t) := (chi t).hom.toAlgebra
    exact (sepWa t 𝔓 hκ hker x hd).commutes r)

/-- The fibre point `X ↦ x mod 𝔓` of `geomPtAt t` over `Spec (sepPair x).Ring`. -/
def sepPt (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓) :
    (geomPtAt t).point.fiber.obj (specE R (sepPair x).Ring) :=
  (Over.homMk (Spec.map (CommRingCat.ofHom (sepW t 𝔓 hκ hker x hd)))
      ((Spec.map_comp _ _).symm.trans ((congrArg Spec.map (sepW_comm t 𝔓 hκ hker x hd)).trans
        (Spec.map_preimage (geomPtAt t).pt))) :
    CategoryTheory.Over.mk (geomPtAt t).pt ⟶ (Scheme.Etale.forget _).obj (specE R (sepPair x).Ring))

omit [IsSepClosed Ω] in
theorem psiS_sepPt (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓)
    (c : (sepPair x).Ring) : psiS t (sepPair x) (sepPt t 𝔓 hκ hker x hd) c = sepWa t 𝔓 hκ hker x hd c := by
  have h : psi t (V := specE R (sepPair x).Ring) (B := CommRingCat.of (sepPair x).Ring)
      (𝟙 (Spec (CommRingCat.of (sepPair x).Ring))) (sepPt t 𝔓 hκ hker x hd) =
      CommRingCat.ofHom (sepW t 𝔓 hκ hker x hd) := by
    apply Spec.map_injective
    exact (Spec.map_preimage _).trans (Category.comp_id _)
  exact congrArg (fun f => f.hom c) h

/-- **The generic lift of `sepPt` sends `X ↦ x`.** -/
theorem gl_sepPt_X (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓) :
    gl t 𝔓 hκ hker (sepPair x) (sepPt t 𝔓 hκ hker x hd) (sepPair x).X = (x : Ω) := by
  let _ : Algebra R (Om t) := (chi t).hom.toAlgebra
  have hu : IsUnit (aeval (x : Ω) (sepPair x).g) := by
    refine isUnit_iff_ne_zero.2 fun h0 => hd ?_
    have h1 : aeval x (derivative (minpoly R (x : Ω))) = 0 := Subtype.ext ((coe_aeval _ x _).trans h0)
    rw [h1]
    exact 𝔓.zero_mem
  let ψ : (sepPair x).Ring →ₐ[R] Ω := (sepPair x).lift (x : Ω) ⟨minpoly.aeval R (x : Ω), hu⟩
  have e1 : psiS t (sepPair x) (sepPt t 𝔓 hκ hker x hd) (sepPair x).X =
      (quotEquiv 𝔓 hκ hker).symm (Ideal.Quotient.mk 𝔓 x) :=
    (psiS_sepPt t 𝔓 hκ hker x hd _).trans ((sepPair x).lift_X _ _)
  have h := genLift_unique 𝔓 (sepPair x) hκ hker (psiS t (sepPair x) (sepPt t 𝔓 hκ hker x hd)) ψ x
    ((sepPair x).lift_X _ _).symm
    ((congrArg (quotEquiv 𝔓 hκ hker) e1).trans (AlgEquiv.apply_symm_apply _ _)).symm
  exact (DFunLike.congr_fun h (sepPair x).X).symm.trans ((sepPair x).lift_X _ _)

theorem genL_sepPt (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓) :
    genL t 𝔓 hκ hker (specE R (sepPair x).Ring) (sepPt t 𝔓 hκ hker x hd) =
      Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker (sepPair x) (sepPt t 𝔓 hκ hker x hd)).toRingHom) :=
  (genL_eq t 𝔓 hκ hker _ _ (sepPair x) (𝟙 _) _
    (Functor.map_id_apply _ _ _)).trans (Category.comp_id _)

/-- An automorphism fixing the generic lift of `sepPt` fixes `x`. -/
theorem fix_of_genL (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓)
    (σ : Ω ≃ₐ[R] Ω)
    (h : Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫
        genL t 𝔓 hκ hker (specE R (sepPair x).Ring) (sepPt t 𝔓 hκ hker x hd) =
      genL t 𝔓 hκ hker (specE R (sepPair x).Ring) (sepPt t 𝔓 hκ hker x hd)) :
    σ (x : Ω) = x := by
  rw [genL_sepPt] at h
  have h2 := Spec.map_injective ((Spec.map_comp _ _).trans h)
  have h3 : σ (gl t 𝔓 hκ hker (sepPair x) (sepPt t 𝔓 hκ hker x hd) (sepPair x).X) =
      gl t 𝔓 hκ hker (sepPair x) (sepPt t 𝔓 hκ hker x hd) (sepPair x).X :=
    congrArg (fun f => f.hom (sepPair x).X) h2
  rw [gl_sepPt_X] at h3
  exact h3

end Nbd

section Conj

end Conj

section Main

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

include k ht in
/-- `sepPt` at the prime `PP A t`. -/
def sepPtA (x : integralClosure A (genS A).Ω)
    (hd : aeval x (derivative (minpoly A (x : (genS A).Ω))) ∉ PP A t) :
    (geomPtAt t).point.fiber.obj (specE A (sepPair x).Ring) :=
  haveI := isAlgClosed_Om k A t ht
  sepPt t (PP A t) (chi_surjective k A t ht) (PP_ker A t) x hd

include k ht in
/-- **C4c**: for `m` in the generic stalk fixed by `II A t`, a standard etale neighbourhood
`(specE A (sepPair x).Ring, sepPtA x hd)` of `t̄` whose specialized generic point is fixed only by elements of the
stabilizer of `m`. -/
theorem exists_sepNbd [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A)))
    (m : stalk Λ F (GenBr.genPt A)) (hm : ∀ σ ∈ II A t, galRep Λ F (GenBr.genPt A) σ m = m) :
    ∃ (x : integralClosure A (genS A).Ω) (hd : aeval x (derivative (minpoly A (x : (genS A).Ω))) ∉ PP A t),
      ∀ σ : Gal (GenBr.genPt A),
        (galAct (GenBr.genPt A) σ).app (specE A (sepPair x).Ring)
            ((spEta k A t ht).hom.app (specE A (sepPair x).Ring) (sepPtA k A t ht x hd)) =
          (spEta k A t ht).hom.app (specE A (sepPair x).Ring) (sepPtA k A t ht x hd) →
        galRep Λ F (GenBr.genPt A) σ m = m := by
  have := isAlgClosed_Om k A t ht
  obtain ⟨x, hxP, hfix, hout⟩ := exists_sep_PP k A t ht F m hm
  have hsep : ∀ σ : Gal (GenBr.genPt A), conj A σ (x : (genS A).Ω) ≠ x → galB (conj A σ) x ∉ PP A t := by
    intro σ hσ
    by_cases hσm : galRep Λ F (GenBr.genPt A) σ m = m
    · exact absurd (congrArg Subtype.val (hfix σ hσm)) hσ
    · exact hout σ hσm
  have hd : aeval x (derivative (minpoly A (x : (genS A).Ω))) ∉ PP A t := by
    let _ : Algebra (κ0 A) (genS A).Ω := (inferInstance : Algebra (κ0 A) (SeparableClosure (κ0 A)))
    have : IsScalarTower A (κ0 A) (genS A).Ω := GenFrac.towerΩ A
    have : Algebra.IsSeparable (κ0 A) (genS A).Ω :=
      (inferInstance : Algebra.IsSeparable (κ0 A) (SeparableClosure (κ0 A)))
    have : Normal (κ0 A) (genS A).Ω := (inferInstance : Normal (κ0 A) (SeparableClosure (κ0 A)))
    refine deriv_notMem (Ω := (genS A).Ω) (κ0 A) (PP A t) (PP_isPrime A t) x hxP fun y hyx hy => ?_
    obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := κ0 A) (genS A).Ω).1 hy
    obtain ⟨σ, hσ⟩ := conj_surj A τ
    have e : galB (conj A σ) x = y := Subtype.ext ((hσ (x : (genS A).Ω)).trans hτ)
    intro hyP
    refine hsep σ (fun h => hyx ?_) ?_
    · exact (congrArg Subtype.val e).symm.trans h
    · rw [e]
      exact hyP
  refine ⟨x, hd, fun σ hb => ?_⟩
  by_contra hσm
  let W := specE A (sepPair x).Ring
  let c := (spT k A t ht).hom.app W (sepPtA k A t ht x hd)
  let τS := (genS A).autHom (Spec.map (CommRingCat.ofHom ((conj A σ : (genS A).Ω ≃ₐ[A] (genS A).Ω) :
    (genS A).Ω →+* (genS A).Ω))) (tau_w (genS A) (genS_pt A) (conj A σ))
  have hcomm := congrArg (fun φ : (geomPtAt (GenBr.genPt A)).point ⟶ (genS A).point => φ.hom.app W c)
    (autHom_etaS A σ)
  have hb' : (etaS A).hom.app W (τS.hom.app W c) = (etaS A).hom.app W c := hcomm.symm.trans hb
  have hinj : ∀ z : (genS A).point.fiber.obj W, (ptIso (eS A)).hom.hom.app W ((etaS A).hom.app W z) = z :=
    fun z => congrArg (fun φ : (genS A).point ⟶ (genS A).point => φ.hom.app W z) (ptIso (eS A)).hom_inv_id
  have h4 : τS.hom.app W c = c :=
    (hinj _).symm.trans ((congrArg (fun z => (ptIso (eS A)).hom.hom.app W z) hb').trans (hinj c))
  have h5 : Spec.map (CommRingCat.ofHom ((conj A σ : (genS A).Ω ≃ₐ[A] (genS A).Ω) : (genS A).Ω →+* (genS A).Ω)) ≫
      genL t (PP A t) (chi_surjective k A t ht) (PP_ker A t) W
        (sepPt t (PP A t) (chi_surjective k A t ht) (PP_ker A t) x hd) =
      genL t (PP A t) (chi_surjective k A t ht) (PP_ker A t) W
        (sepPt t (PP A t) (chi_surjective k A t ht) (PP_ker A t) x hd) :=
    congrArg (fun z => ((genS A).liftOf z).left) h4
  have h6 := fix_of_genL t (PP A t) (chi_surjective k A t ht) (PP_ker A t) x hd (conj A σ) h5
  have e7 : galB (conj A σ) x = x := Subtype.ext h6
  apply hout σ hσm
  rw [e7]
  exact hxP

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_SpNat =====
section

/-!
# S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`

For an open immersion `j : Spec A ⟶ P¹` and a closed point `s`, the isomorphism
`Inert.stalkEquivInert K j s G hG hs : (j_* G)_s̄ ≃ M^{I_s}` (and `GenTr.stalkEquivGen`) has as underlying map the
morphism **`spHom j s hs G : (j_* G)_s̄ ⟶ G_η̄`**, defined for every sheaf `G` (no lisse hypothesis):
transport along `p1Chart k s (p1Pt k s) = s`, `PushBC.stkBC`, the specialization `sheafFiber spEta`, `GenTr.genIso`.
* `paste4` (pasting four commutative squares); naturality of the pieces: `eqToHom_stalk_natural`, `resTrIso_natural`, `chainIso_natural`, `trIso_natural`,
  `genIso_natural`, `stkBC_natural`;
* **`spHom_natural`**: `(j_* φ)_s̄ ≫ spHom G' = spHom G ≫ φ_η̄`;
* `stalkEquivGen_val`, `stalkEquivInert_val` (both `rfl`) and **`spS_natural`** (elementwise, for lisse `G`, `G'`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpNat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt

section Pt

end Pt

section Paste

end Paste

section Tr

end Tr

section Chain

end Chain

section Gen

end Gen

section BC

end BC

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

/-- **The specialization map `(j_* G)_s̄ ⟶ G_η̄`** (any `G`): transport to the chart point, `stkBC`, the
specialization `sheafFiber spEta` on the chart, and `genIso`. -/
def spHom (G : EtSh Λ (Spec (CommRingCat.of A))) : stalk Λ ((push j Λ).obj G) s ⟶ stalk Λ G (GenBr.genPt A) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  eqToHom (congrArg (stalk Λ ((push j Λ).obj G)) (p1Chart_p1Pt k s).symm) ≫
    (stkBC (p1Chart k s) j Λ G (p1Pt k s)).hom ≫
    (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
      (spEta k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs))).app
        ((push (pullback.fst (p1Chart k s) j) Λ).obj ((res (pullback.snd (p1Chart k s) j) Λ).obj G)) ≫
    (genIso (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ G).hom

end P1

end RamanujanPetersson.EtCompact.SpNat

end

end

-- ===== S4.Def_RP_EtCompact_SpPr =====
section

/-!
# S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`

`SpNat.spHom` restricts along the chart with `StkTr.resStkIso` (built from `pullIsoRes`, a `leftAdjointUniq`, with no
germ formula). **`spHom' j s hs G`** does that step with `GalTr.resTrIso` (germ formulas in `GGerm`) instead:
* `thetaIso j s G` (an automorphism-type iso of `(j_* G)_s̄`) and **`spHom'_eq : spHom' G = θ.hom ≫ spHom G`**;
* `paste5`, **`spHom'_natural`**;
* **`stalkEquivInert' K j s G hG hs : (j_* G)_s̄ ≃ₗ M^{I_s}`** with `stalkEquivInert'_val` (underlying map `spHom'`);
* `eqToHom_gg` (transport of global germs along an equality of points).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpPr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpNat RamanujanPetersson.EtCompact.GGerm

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

/-- **The germ-computable specialization map `(j_* G)_s̄ ⟶ G_η̄`**: as `spHom`, with the chart restriction done
by `resTrIso`. -/
def spHom' (G : EtSh Λ (Spec (CommRingCat.of A))) : stalk Λ ((push j Λ).obj G) s ⟶ stalk Λ G (GenBr.genPt A) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  eqToHom (congrArg (stalk Λ ((push j Λ).obj G)) (p1Chart_p1Pt k s).symm) ≫
    (resTrIso (p1Chart k s) (p1Pt k s) Λ ((push j Λ).obj G)).inv ≫
    ((geomPtAt (p1Pt k s)).stalkF Λ).map ((pushResBC (p1Chart k s) j Λ).hom.app G) ≫
    (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
      (spEta k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs))).app
        ((push (pullback.fst (p1Chart k s) j) Λ).obj ((res (pullback.snd (p1Chart k s) j) Λ).obj G)) ≫
    (genIso (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ G).hom

/-- The comparison iso of `(j_* G)_s̄` between the two chart restrictions. -/
def thetaIso (G : EtSh Λ (Spec (CommRingCat.of A))) :
    stalk Λ ((push j Λ).obj G) s ≅ stalk Λ ((push j Λ).obj G) s :=
  (eqToIso (congrArg (stalk Λ ((push j Λ).obj G)) (p1Chart_p1Pt k s))).symm ≪≫
    (resTrIso (p1Chart k s) (p1Pt k s) Λ ((push j Λ).obj G)).symm ≪≫
    (StkTr.resStkIso (p1Chart k s) Λ (p1Pt k s)).app ((push j Λ).obj G) ≪≫
    eqToIso (congrArg (stalk Λ ((push j Λ).obj G)) (p1Chart_p1Pt k s))

/-- **`spHom' = θ ≫ spHom`.** -/
theorem spHom'_eq (G : EtSh Λ (Spec (CommRingCat.of A))) :
    spHom' j s hs G = (thetaIso j s G).hom ≫ SpNat.spHom j s hs G := by
  simp only [spHom', SpNat.spHom, thetaIso, stkBC, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, Iso.app_hom,
    Iso.app_inv, Functor.mapIso_hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.hom_inv_id_app_assoc]

/-- **Naturality of `spHom'`** in the sheaf. -/
theorem spHom'_natural {G G' : EtSh Λ (Spec (CommRingCat.of A))} (φ : G ⟶ G') :
    ((geomPtAt s).stalkF Λ).map ((push j Λ).map φ) ≫ spHom' j s hs G' =
      spHom' j s hs G ≫ ((geomPtAt (GenBr.genPt A)).stalkF Λ).map φ := by
  have : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  have n1 := eqToHom_stalk_natural Λ ((push j Λ).map φ) (p1Chart_p1Pt k s).symm
  have n2 := resTrIso_inv_natural (p1Chart k s) (p1Pt k s) ((push j Λ).map φ)
  have n3 : ((geomPtAt (p1Pt k s)).stalkF Λ).map ((res (p1Chart k s) Λ).map ((push j Λ).map φ)) ≫
      ((geomPtAt (p1Pt k s)).stalkF Λ).map ((pushResBC (p1Chart k s) j Λ).hom.app G') =
      ((geomPtAt (p1Pt k s)).stalkF Λ).map ((pushResBC (p1Chart k s) j Λ).hom.app G) ≫
        ((geomPtAt (p1Pt k s)).stalkF Λ).map ((push (pullback.fst (p1Chart k s) j) Λ).map
          ((res (pullback.snd (p1Chart k s) j) Λ).map φ)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ ((pushResBC (p1Chart k s) j Λ).hom.naturality φ)
  have n4 : ((geomPtAt (p1Pt k s)).stalkF Λ).map
        ((push (pullback.fst (p1Chart k s) j) Λ).map ((res (pullback.snd (p1Chart k s) j) Λ).map φ)) ≫
      (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
        (spEta k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs))).app
          ((push (pullback.fst (p1Chart k s) j) Λ).obj ((res (pullback.snd (p1Chart k s) j) Λ).obj G')) =
      (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
        (spEta k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs))).app
          ((push (pullback.fst (p1Chart k s) j) Λ).obj ((res (pullback.snd (p1Chart k s) j) Λ).obj G)) ≫
        ((geomPtAt (GenBr.genPt (Polynomial k))).stalkF Λ).map
          ((push (pullback.fst (p1Chart k s) j) Λ).map ((res (pullback.snd (p1Chart k s) j) Λ).map φ)) :=
    (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
      (spEta k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs))).naturality
    ((push (pullback.fst (p1Chart k s) j) Λ).map ((res (pullback.snd (p1Chart k s) j) Λ).map φ))
  have n5 := genIso_natural (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ φ
  unfold spHom'
  exact paste5 n1.symm n2 n3 n4 n5

end P1

end RamanujanPetersson.EtCompact.SpPr

end

end

-- ===== S4.Def_RP_EtCompact_SpOne =====
section

/-!
# S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`

* `toId`, `restr_eq`, `restr1`-`restr3`: restrictions of a global section `z` only depend on the source object;
* section formulas `unit_sec`, `counit_sec`, `pushResBC_sec` (all `rfl`);
* `chainIso_gg`, `trIso_gg`, `genIso_gg`: the generic-stalk transport on global germs;
* **`spHom'_gg`**: `κ_F (gg s F z) = gg (j η) F z` for `κ_F = unit_s ≫ spHom' ≫ resTrIso j η` and global `z`;
* `oneStalk_gg`, **`spOne`**: `κ` sends `1_s̄` to `1_{j η̄}` for the constant sheaf `Λ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpOne

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.GGerm RamanujanPetersson.EtCompact.SpPr

section Restr

end Restr

section Sec

end Sec

section Chain

end Chain

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

/-- **The specialization map on global germs**: `κ_F (gg s F z) = gg (j η) F z`. -/
theorem spHom'_gg (F : EtSh Λ (P1 k)) (z : F.obj.obj (op (etId (P1 k)))) :
    (resTrIso j (GenBr.genPt A) Λ F).hom.hom ((spHom' j s hs ((res j Λ).obj F)).hom
      ((((geomPtAt s).stalkF Λ).map ((resAdj j Λ).unit.app F)).hom (gg (geomPtAt s) F z))) =
    gg (geomPtAt (j (GenBr.genPt A))) F z := by
  have : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  have hA := map_gg (geomPtAt s) ((resAdj j Λ).unit.app F) z
  have hB := eqToHom_gg ((push j Λ).obj ((res j Λ).obj F)) (p1Chart_p1Pt k s).symm
    ((((resAdj j Λ).unit.app F).hom.app (op (etId (P1 k)))).hom z)
  have hC := resTrIso_inv_gg (p1Chart k s) (p1Pt k s) ((push j Λ).obj ((res j Λ).obj F))
    (toId ((etComp (p1Chart k s)).obj (etId (A1 k)))) ((((resAdj j Λ).unit.app F).hom.app (op (etId (P1 k)))).hom z)
  have hD := map_gg (geomPtAt (p1Pt k s)) ((pushResBC (p1Chart k s) j Λ).hom.app ((res j Λ).obj F))
    ((((push j Λ).obj ((res j Λ).obj F)).obj.map (toId ((etComp (p1Chart k s)).obj (etId (A1 k)))).op).hom
      ((((resAdj j Λ).unit.app F).hom.app (op (etId (P1 k)))).hom z))
  have hW : ((((pushResBC (p1Chart k s) j Λ).hom.app ((res j Λ).obj F)).hom.app (op (etId (A1 k)))).hom
      ((((push j Λ).obj ((res j Λ).obj F)).obj.map (toId ((etComp (p1Chart k s)).obj (etId (A1 k)))).op).hom
        ((((resAdj j Λ).unit.app F).hom.app (op (etId (P1 k)))).hom z))) =
      (F.obj.map (toId ((etComp j).obj ((etComp (pullback.snd (p1Chart k s) j)).obj
        ((etPull (pullback.fst (p1Chart k s) j)).obj (etId (A1 k)))))).op).hom z :=
    restr3 F z ((etComp j).map (𝟙 ((etComp (pullback.snd (p1Chart k s) j)).obj
        ((etPull (pullback.fst (p1Chart k s) j)).obj (etId (A1 k))))))
      ((etComp j).map ((etBC (p1Chart k s) j).inv.app (etId (A1 k))))
      ((etComp j).map ((etPull j).map (toId ((etComp (p1Chart k s)).obj (etId (A1 k))))))
      ((etCompAdj j).counit.app (etId (P1 k))) (toId _)
  have hE := sheafFiber_gg (spEta k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs))
    ((push (pullback.fst (p1Chart k s) j) Λ).obj ((res (pullback.snd (p1Chart k s) j) Λ).obj ((res j Λ).obj F)))
    ((F.obj.map (toId ((etComp j).obj ((etComp (pullback.snd (p1Chart k s) j)).obj
        ((etPull (pullback.fst (p1Chart k s) j)).obj (etId (A1 k)))))).op).hom z)
  have hF := genIso_gg (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) j F z
    (toId _) (toId ((etComp j).obj (etId (Spec (CommRingCat.of A)))))
  have hG := resTrIso_gg j (GenBr.genPt A) F (toId ((etComp j).obj (etId (Spec (CommRingCat.of A))))) z
  show (resTrIso j (GenBr.genPt A) Λ F).hom.hom
      ((genIso (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ
          ((res j Λ).obj F)).hom.hom
        (((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
          (spEta k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs))).app
            ((push (pullback.fst (p1Chart k s) j) Λ).obj
              ((res (pullback.snd (p1Chart k s) j) Λ).obj ((res j Λ).obj F)))).hom
          ((((geomPtAt (p1Pt k s)).stalkF Λ).map ((pushResBC (p1Chart k s) j Λ).hom.app ((res j Λ).obj F))).hom
            ((resTrIso (p1Chart k s) (p1Pt k s) Λ ((push j Λ).obj ((res j Λ).obj F))).inv.hom
              ((eqToHom (congrArg (stalk Λ ((push j Λ).obj ((res j Λ).obj F))) (p1Chart_p1Pt k s).symm)).hom
                ((((geomPtAt s).stalkF Λ).map ((resAdj j Λ).unit.app F)).hom (gg (geomPtAt s) F z))))))) = _
  exact (congrArg _ ((congrArg _ ((congrArg _ ((congrArg _ ((congrArg _ ((congrArg _ hA).trans hB)).trans
    hC)).trans (hD.trans (congrArg _ hW)))).trans hE)).trans hF)).trans hG

/-- **`spOne`: the specialization map sends `1` to `1`**: `κ (1_s̄) = 1_{j η̄}` for the constant sheaf `Λ` on `P¹`. -/
theorem spOne :
    (resTrIso j (GenBr.genPt A) Λ (unitSh Λ (P1 k))).hom.hom
      ((spHom' j s hs ((res j Λ).obj (unitSh Λ (P1 k)))).hom
        ((((geomPtAt s).stalkF Λ).map ((resAdj j Λ).unit.app (unitSh Λ (P1 k)))).hom (oneStalk Λ s))) =
      oneStalk Λ (j (GenBr.genPt A)) := by
  rw [oneStalk_gg s, oneStalk_gg (j (GenBr.genPt A))]
  exact spHom'_gg j s hs (unitSh Λ (P1 k)) _

end P1

end RamanujanPetersson.EtCompact.SpOne

end

end

-- ===== S4.Def_RP_JacRRFam_A =====
section

/-!
# Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)

The abstract repartition calculus of `RamanujanPetersson.RR` (lib/S3/RR_A, RR_B) counts with
`AddSubgroup.relIndex` over a FINITE field.  Here the counting layer is redone over an ARBITRARY
field `K` (for instance a non-perfect function field `K = k(V)`) with the `ℕ∞`-valued codimension
`cd H H' = dim_K H' / (H ∩ H')`.  The definitions of part A of S3 (`Data`, `ball`, `AD`, `adeles`,
`Fs`, `LD`, `ell`, `div`, `degD`) are reused unchanged.

Main results: the codimension calculus (`cd_add`, `cd_split`, `cd_comap`, `cd_map_of_injective`,
`cd_eq_zero_iff`, `cd_of_le_fd`, `fd_of_cd`), the axioms `Data.AxiomsK0` / `Data.AxiomsK`
(local index `cd (ball i n) (ball i (n+1)) = deg i`), and the global index computation
`cd_AD_le`, `finite_LDK`, `ell_sub_leK`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero Module

namespace RamanujanPetersson.RR

/-! ### The codimension of two subspaces -/

section Codim

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

@[simp] theorem cd_self (H : Submodule K V) : cd H H = 0 := cd_eq_zero_iff.2 le_rfl

end Codim

/-! ### The axioms over an arbitrary field and the global index -/

namespace Data

variable {K F ι : Type*} [Field K] [Field F] [Algebra K F] (d : Data K F ι)

/-- The local axioms over an arbitrary field `K`: places exist and have positive degree, the
local index `dim (ball i (n+1) / ball i n) = deg i`, the product formula and `dim L(0) < ∞`. -/
structure AxiomsK0 : Prop where
  nonempty : Nonempty ι
  deg_pos : ∀ i, 0 < d.deg i
  localIndex : ∀ i (n : ℤ), cd (d.ball i n) (d.ball i (n + 1)) = d.deg i
  deg_div : ∀ f : F, f ≠ 0 → d.degD (d.div f) = 0
  finite_L0 : FiniteDimensional K (d.LD 0)

variable {d}

theorem cd_LD [Nonempty ι] (D E : ι →₀ ℤ) :
    cd (d.LD D) (d.LD E) = cd (d.AD D ⊓ d.Fs) (d.AD E ⊓ d.Fs) := by
  rw [← d.map_LD, ← d.map_LD, cd_map_of_injective _ d.const_injective]

end Data

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacRRFam_C =====
section

/-!
# Places over an arbitrary field, part C: dimensions of quotients of Dedekind domains

For a Dedekind domain `S` that is an algebra over a field `K`, `dq K I = dim_K (S ⧸ I)` (in `ℕ∞`)
is additive on products of nonzero ideals (`dq_mul`), so `dim_K S/(a) = Σ_P cnt_P(a) deg P`
(`finrank_quot_span`). This replaces the cardinality counting of S3-Places (which needs a finite
field). Also: `dim_K Oinf/(y) = -intDegree y` for the valuation ring at infinity of `K(x)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.RR (cd cd_add cd_sup_left cd_comap cd_eq_zero_iff cd_eq_map)
open RamanujanPetersson.Places (Oinf ord cnt ord_algebraMap mem_Oinf_iff' X_ne_zero')

section DimQuot

variable (K : Type*) [Field K] {S : Type*} [CommRing S] [Algebra K S]

variable {K}

theorem dq_top : dq K (⊤ : Ideal S) = 0 := by
  unfold dq; exact cd_eq_zero_iff.2 fun x _ => Submodule.mem_top

variable [IsDedekindDomain S]

theorem dq_mul {I J : Ideal S} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : dq K (I * J) = dq K I + dq K J := by
  have key : ∀ J : Ideal S, J ≠ ⊥ → ∀ I : Ideal S, I ≠ ⊥ → dq K (I * J) = dq K I + dq K J := by
    intro J
    refine UniqueFactorizationMonoid.induction_on_prime J ?_ ?_ ?_
    · intro h; exact absurd Ideal.zero_eq_bot h
    · intro x hx _ I _
      rw [Ideal.isUnit_iff.1 hx, Ideal.mul_top, dq_top, add_zero]
    · intro a p ha hp ih _ I hI
      have hp0 : p ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact hp.ne_zero
      have ha' : a ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact ha
      have hpP : p.IsPrime := (Ideal.prime_iff_isPrime hp0).1 hp
      have hI0 : I ≠ 0 := by rwa [Ideal.zero_eq_bot]
      have hIa : I * a ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact mul_ne_zero hI0 ha
      rw [show I * (p * a) = (I * a) * p by ring, dq_mul_prime hIa hpP hp0, ih ha' I hI,
        mul_comm p a, dq_mul_prime ha' hpP hp0, ← add_assoc]
  exact key J hJ I hI

end DimQuot

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_JacRRFam_D =====
section

/-!
# Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients

`FDQ K S`: every `S ⧸ (a)`, `a ≠ 0`, is finite-dimensional over `K`. Then `deg K P = dim_K S/P > 0`,
`ord`, `divS` (Fintype-free copies of S3-Places), and `dim_K S/(a) = Σ_P cnt_P(a) deg P`
(`finrank_quot_span`). For `Oinf K`: `dim_K Oinf/(y) = -intDegree y` (`finrank_quot_Oinf`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.Places (Oinf ord cnt deg degS mem_Oinf_iff' X_ne_zero')

section Generic

variable (K : Type*) [Field K] (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra K S]

variable {K S}

theorem dq_eq_finrank {I : Ideal S} (h : Module.Finite K (S ⧸ I)) :
    dq K I = (finrank K (S ⧸ I) : ℕ∞) := by
  rw [dq_eq_rank, ← Module.finrank_eq_rank]
  simp

variable {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L]

theorem ord_algebraMap (P : HeightOneSpectrum S) {a : S} (ha : a ≠ 0) :
    ord P (algebraMap S L a) = cnt P a := by
  rw [ord, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_def, if_neg ha,
    WithZero.log_exp, neg_neg, cnt]

theorem ord_mul (P : HeightOneSpectrum S) {f g : L} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord P (f * g) = ord P f + ord P g := by
  rw [ord, ord, ord, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hf)
    ((Valuation.ne_zero_iff _).mpr hg)]; ring

theorem ord_div (P : HeightOneSpectrum S) {f g : L} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord P (f / g) = ord P f - ord P g := by
  rw [ord, ord, ord, map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).mpr hf)
    ((Valuation.ne_zero_iff _).mpr hg)]; ring

theorem finite_cnt {a : S} (ha : a ≠ 0) : {P : HeightOneSpectrum S | cnt P a ≠ 0}.Finite := by
  have h := Filter.eventually_cofinite.mp (Associates.finite_factors (I := Ideal.span {a})
    (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]))
  refine h.subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq, cnt] at hP ⊢
  exact_mod_cast hP

theorem degS_sub (D E : HeightOneSpectrum S →₀ ℤ) : degS K (D - E) = degS K D - degS K E := by
  unfold degS
  rw [Finsupp.sum_sub_index]
  intro P a b; ring

theorem finite_of_dq_eq {I : Ideal S} {n : ℕ} (h : dq K I = n) :
    Module.Finite K (S ⧸ I) ∧ finrank K (S ⧸ I) = n := by
  rw [dq_eq_rank, Cardinal.toENat_eq_natCast] at h
  exact ⟨Module.rank_lt_aleph0_iff.1 (h ▸ Cardinal.natCast_lt_aleph0), Module.finrank_eq_of_rank_eq h⟩

end Generic

section OinfDim

end OinfDim

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_JacRRFam_H =====
section

/-!
# Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields

For a function field `F / K(x)` over an ARBITRARY field `K` (no finiteness, no perfectness),
`ffDataK K F` satisfies all axioms `AxiomsK` (`ffDataK_axioms`): the Riemann input uses the pole
divisor `B` of `x` and the pole divisor `C` of an integral basis (Fintype-free port of S3 `RR_C`).
Consequences: Riemann-Roch `riemannRochFK`, and for `constField K F = ⊥` (e.g. a geometrically
integral curve) `ℓ(D) = deg D + 1 - g` for `deg D ≥ 2g - 1` (`ellFK_eq_of_deg`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.RR

section RiemannInputK

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem degS_zeroK {S : Type*} [CommRing S] [IsDedekindDomain S] [Algebra K S] :
    Places.degS K (0 : HeightOneSpectrum S →₀ ℤ) = 0 := by
  simp [Places.degS]

end RiemannInputK

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacLaw_Step =====
section

/-!
# S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`

* `nuF D y = Z(sec y) \ A` for a point `y = A` of `Sym^d` (the negation `ν` as a finset); `card_nuF`,
  `zeroFin_eq_union`, `disjoint_nuF`.
* `swap_step`: if `A = P ⊔ Q` and `A' = P ∪ ν(A)` then `ν'(A') = Q` (any choice data with the same `Hn`): every law
  identity `r(a, m(a,b)) = b`, `m(a, r(a,c)) = c`, ... is two applications of it.
* `nuStep D ψ : Sym^g → T[1/ψ(good)]` for any `ψ : Sym^d → T` (`T` reduced f.g.): the composite of `ψ` and `ν`;
  `ptSet_nuStep` (its points are `nuF D (ψ x)`), `baseAway`, `exists_baseAway`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Away

variable {K : Type*} [Field K] {T : Type*} [CommRing T] [Algebra K T]

theorem baseAway_ne (u : T) (x : Localization.Away u →ₐ[K] K) : baseAway u x u ≠ 0 := by
  rw [baseAway_apply]
  exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away u) u).map x).ne_zero

end Away

namespace NuData

end NuData

section Step

namespace NuData

end NuData

end Step

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Sch =====
section

/-!
# S4-JacLaw, file O10b: from algebraic chunk data on `R` to a `StrictChunk` on `Spec R`

* `kpt x`: the point of `Spec A` of a `K`-point `x : A →ₐ[K] K`; `comap_kpt`, `kpt_injective`, `isClosed_kpt`,
  `exists_kpt` (closed points are `kpt`s for `K` algebraically closed and `A` of finite type), `SpecMap_kpt`.
* `AffChunk K R`: a law `μ : R → (R ⊗ R)[1/ω]` with point-level inverse data for `Φ = (pr₁, m)` and `Ψ = (m, pr₂)`
  (the hypotheses of `isOpenImmersion_of_ptInv`), fibres and associativity at `K`-points.
* `AffChunk.toStrict`: the `StrictChunk` on `Spec R` (structure map `sR K R`), `Ω = D(ω) ⊆ Spec (R ⊗ R) ≅ X ×_K X`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open CategoryTheory Limits AlgebraicGeometry RamanujanPetersson.JacSym RamanujanPetersson.JacChunk
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section Kpt

end Kpt

section Sch

variable {K : Type u} [Field K] {R : Type u} [CommRing R] [Algebra K R]

variable [IsAlgClosed K] [IsDomain R] [Algebra.FiniteType K R]

namespace AffChunk

variable (C : AffChunk K R)

/-- The strict group chunk on `Spec R` defined by algebraic chunk data. -/
noncomputable def toStrict : StrictChunk (k := K) (sR K R) where
  Ω := (jAway C.ω).opensRange
  m := (jAway C.ω).isoOpensRange.inv ≫ Spec.map (CommRingCat.ofHom (C.μ : R →+* _))
  Φ := (jAway C.ω).isoOpensRange.inv ≫ Spec.map (CommRingCat.ofHom (phiS C.μ : R ⊗[K] R →+* _)) ≫
    (pullbackSpecIso K R R).inv
  Φ_fst := by
    rw [← Scheme.Hom.isoOpensRange_inv_comp (jAway C.ω)]
    simp only [Category.assoc, eInv_fst, jAway_fst, SpecMap_comp, phiS_incL]
  Φ_snd := by simp only [Category.assoc, eInv_snd, SpecMap_comp, phiS_incR]
  isOpenImmersion_Φ := by
    have := isOpenImmersion_of_ptInv (phiS C.μ) C.gΦ C.Φ1 C.Φ3 C.Φ4
    infer_instance
  Ψ := (jAway C.ω).isoOpensRange.inv ≫ Spec.map (CommRingCat.ofHom (psiS C.μ : R ⊗[K] R →+* _)) ≫
    (pullbackSpecIso K R R).inv
  Ψ_fst := by simp only [Category.assoc, eInv_fst, SpecMap_comp, psiS_incL]
  Ψ_snd := by
    rw [← Scheme.Hom.isoOpensRange_inv_comp (jAway C.ω)]
    simp only [Category.assoc, eInv_snd, jAway_snd, SpecMap_comp, psiS_incR]
  isOpenImmersion_Ψ := by
    have := isOpenImmersion_of_ptInv (psiS C.μ) C.gΨ C.Ψ1 C.Ψ3 C.Ψ4
    infer_instance
  fib_left a ha := by
    obtain ⟨y, rfl⟩ := exists_kpt (K := K) (A := R) a ha
    obtain ⟨x, hx⟩ := C.fibL y
    exact ⟨jAway C.ω (kpt x), Scheme.Hom.mem_opensRange.2 ⟨kpt x, rfl⟩, isClosed_jAway C.ω x,
      by rw [fst_jAway, hx]⟩
  fib_right b hb := by
    obtain ⟨y, rfl⟩ := exists_kpt (K := K) (A := R) b hb
    obtain ⟨x, hx⟩ := C.fibR y
    exact ⟨jAway C.ω (kpt x), Scheme.Hom.mem_opensRange.2 ⟨kpt x, rfl⟩, isClosed_jAway C.ω x,
      by rw [snd_jAway, hx]⟩
  assoc z₁ z₂ z₃ z₄ h₁ h₂ h₃ h₄ e₁ e₂ e₃ e₄ e₅ := by
    obtain ⟨x₁, hz₁, hi₁⟩ := exists_pt_jAway C.ω z₁ h₁
    obtain ⟨x₂, hz₂, hi₂⟩ := exists_pt_jAway C.ω z₂ h₂
    obtain ⟨x₃, hz₃, hi₃⟩ := exists_pt_jAway C.ω z₃ h₃
    obtain ⟨x₄, hz₄, hi₄⟩ := exists_pt_jAway C.ω z₄ h₄
    rw [hz₁, hz₂, snd_jAway, fst_jAway] at e₁
    rw [hz₃, fst_jAway, mS_apply C.ω C.μ z₁ x₁ hi₁] at e₂
    rw [hz₃, hz₂, snd_jAway, snd_jAway] at e₃
    rw [hz₄, hz₁, fst_jAway, fst_jAway] at e₄
    rw [hz₄, snd_jAway, mS_apply C.ω C.μ z₂ x₂ hi₂] at e₅
    rw [mS_apply C.ω C.μ z₃ x₃ hi₃, mS_apply C.ω C.μ z₄ x₄ hi₄, C.assoc x₁ x₂ x₃ x₄ (kpt_injective e₁)
      (kpt_injective e₂) (kpt_injective e₃) (kpt_injective e₄) (kpt_injective e₅)]

end AffChunk

end Sch

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_ShrinkA =====
section

/-!
# S4-JacLaw, file O10d-1: tools for shrinking a chunk

* `pair a b`: the `K`-point `(a, b)` of `S ⊗ S`; slices `slL a` (`t ↦ t(a, ·)`), `slR b`.
* Nullstellensatz on a domain: three nonempty basic opens meet (`exists_pt_ne3`).
* `numA e`: a numerator of `e ∈ T[1/ω]` vanishing off `D(ω)`.
* `liftPt`: extend `A → B` to `A[1/ω]` when `ω` vanishes at no point of `B`.
* Base change to `R = S[1/u]`: `jj`, `extW`, `extK`, `extN` and their point lemmas.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section Pair

end Pair

section Num

end Num

section Lift

end Lift

section Ext

variable {K : Type u} [Field K] {S : Type u} [CommRing S] [Algebra K S] (u : S)

variable [IsAlgClosed K] [Algebra.FiniteType K S] {ω : S ⊗[K] S} (e : S ⊗[K] S)
  (ν : S →ₐ[K] Localization.Away ω)

theorem extW_pt (y : Localization.Away (extW u e ν) →ₐ[K] K) :
    pair ((pL y).comp (awayι u)) ((pR y).comp (awayι u)) (e * numA (ν u)) ≠ 0 := by
  rw [← jj_pt]
  exact baseAway_ne _ y

/-- `T[1/ω] → (S[1/u] ⊗ S[1/u])[1/w]`. -/
noncomputable def extK : Localization.Away ω →ₐ[K] Localization.Away (extW u e ν) :=
  liftPt ((awayι (extW u e ν)).comp (jj K u)) ω fun y => by
    have h := extW_pt u e ν y
    rw [map_mul] at h
    have h' := numA_base (ν u) _ (right_ne_zero_of_mul h)
    rw [← jj_pt] at h'
    exact h'

theorem extK_comp : (extK u e ν).comp (awayι ω) = (awayι (extW u e ν)).comp (jj K u) := liftPt_comp _ _ _

theorem extK_pt (y : Localization.Away (extW u e ν) →ₐ[K] K) :
    (y.comp (extK u e ν)).comp (awayι ω) = pair ((pL y).comp (awayι u)) ((pR y).comp (awayι u)) := by
  rw [AlgHom.comp_assoc, extK_comp, ← AlgHom.comp_assoc, jj_pt]

theorem extK_base (y : Localization.Away (extW u e ν) →ₐ[K] K) :
    (y.comp (extK u e ν)).comp (awayι ω) = (y.comp (awayι (extW u e ν))).comp (jj K u) := by
  rw [AlgHom.comp_assoc, extK_comp, ← AlgHom.comp_assoc]

theorem extK_pL (y : Localization.Away (extW u e ν) →ₐ[K] K) :
    pL (y.comp (extK u e ν)) = (pL y).comp (awayι u) :=
  (congrArg (fun z => z.comp includeLeft) (extK_pt u e ν y)).trans (pair_incL _ _)

theorem extK_pR (y : Localization.Away (extW u e ν) →ₐ[K] K) :
    pR (y.comp (extK u e ν)) = (pR y).comp (awayι u) :=
  (congrArg (fun z => z.comp includeRight) (extK_pt u e ν y)).trans (pair_incR _ _)

theorem extK_uL (y : Localization.Away (extW u e ν) →ₐ[K] K) : (pL (y.comp (extK u e ν))) u ≠ 0 := by
  rw [extK_pL]; exact baseAway_ne u (pL y)

theorem extK_uR (y : Localization.Away (extW u e ν) →ₐ[K] K) : (pR (y.comp (extK u e ν))) u ≠ 0 := by
  rw [extK_pR]; exact baseAway_ne u (pR y)

theorem extK_e (y : Localization.Away (extW u e ν) →ₐ[K] K) : ((y.comp (extK u e ν)).comp (awayι ω)) e ≠ 0 := by
  have h := extW_pt u e ν y
  rw [map_mul, ← extK_pt u e ν y] at h
  exact left_ne_zero_of_mul h

/-- `ν` extended to `S[1/u] → (S[1/u] ⊗ S[1/u])[1/w]`. -/
noncomputable def extN : Localization.Away u →ₐ[K] Localization.Away (extW u e ν) :=
  liftPt ((extK u e ν).comp ν) u fun y => by
    have h := extW_pt u e ν y
    rw [map_mul, ← extK_pt u e ν y] at h
    exact (numA_pt (ν u) (y.comp (extK u e ν))).1 (right_ne_zero_of_mul h)

theorem extN_comp : (extN u e ν).comp (awayι u) = (extK u e ν).comp ν := liftPt_comp _ _ _

theorem extK_nu (y : Localization.Away (extW u e ν) →ₐ[K] K) :
    (y.comp (extK u e ν)).comp ν = (y.comp (extN u e ν)).comp (awayι u) := by
  rw [AlgHom.comp_assoc, ← extN_comp, ← AlgHom.comp_assoc]

theorem phiS_ext : (phiS (extN u e ν)).comp (jj K u) = (extK u e ν).comp (phiS ν) := by
  refine tensor_ext ?_ ?_
  · show (phiS (extN u e ν)).comp ((jj K u).comp includeLeft) = (extK u e ν).comp ((phiS ν).comp includeLeft)
    rw [jj_incL, phiS_incL]
    show ((phiS (extN u e ν)).comp includeLeft).comp (awayι u) = ((extK u e ν).comp (awayι ω)).comp includeLeft
    rw [phiS_incL, extK_comp]
    show (awayι (extW u e ν)).comp (includeLeft.comp (awayι u)) =
      (awayι (extW u e ν)).comp ((jj K u).comp includeLeft)
    rw [jj_incL]
  · show (phiS (extN u e ν)).comp ((jj K u).comp includeRight) = (extK u e ν).comp ((phiS ν).comp includeRight)
    rw [jj_incR, phiS_incR]
    show ((phiS (extN u e ν)).comp includeRight).comp (awayι u) = (extK u e ν).comp ν
    rw [phiS_incR, extN_comp]

theorem psiS_ext : (psiS (extN u e ν)).comp (jj K u) = (extK u e ν).comp (psiS ν) := by
  refine tensor_ext ?_ ?_
  · show (psiS (extN u e ν)).comp ((jj K u).comp includeLeft) = (extK u e ν).comp ((psiS ν).comp includeLeft)
    rw [jj_incL, psiS_incL]
    show ((psiS (extN u e ν)).comp includeLeft).comp (awayι u) = (extK u e ν).comp ν
    rw [psiS_incL, extN_comp]
  · show (psiS (extN u e ν)).comp ((jj K u).comp includeRight) = (extK u e ν).comp ((psiS ν).comp includeRight)
    rw [jj_incR, psiS_incR]
    show ((psiS (extN u e ν)).comp includeRight).comp (awayι u) = ((extK u e ν).comp (awayι ω)).comp includeRight
    rw [psiS_incR, extK_comp]
    show (awayι (extW u e ν)).comp (includeRight.comp (awayι u)) =
      (awayι (extW u e ν)).comp ((jj K u).comp includeRight)
    rw [jj_incR]

theorem extK_phi (y : Localization.Away (extW u e ν) →ₐ[K] K) :
    (y.comp (extK u e ν)).comp (phiS ν) = (y.comp (phiS (extN u e ν))).comp (jj K u) := by
  rw [AlgHom.comp_assoc, ← phiS_ext, ← AlgHom.comp_assoc]

theorem extK_psi (y : Localization.Away (extW u e ν) →ₐ[K] K) :
    (y.comp (extK u e ν)).comp (psiS ν) = (y.comp (psiS (extN u e ν))).comp (jj K u) := by
  rw [AlgHom.comp_assoc, ← psiS_ext, ← AlgHom.comp_assoc]

end Ext

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_ShrinkC =====
section

/-!
# S4-JacLaw, file O10d-3: the `AffChunk` on `S[1/u0]`

`PreChunk.toAff`: the birational law of a `PreChunk K S`, base-changed to `R = S[1/u0]`, is an `AffChunk K R`
(`ω' = e·num(μ u0)` with `e = t1 t2`, `ωΦ = num(ρ u0)`, `ωΨ = num(λ u0)`); `PreChunk.toStrict'` is its strict chunk.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open CategoryTheory AlgebraicGeometry RamanujanPetersson.JacChunk
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

namespace PreChunk

variable {K : Type u} [Field K] [IsAlgClosed K] {S : Type u} [CommRing S] [Algebra K S]
  [Algebra.FiniteType K S] (P : PreChunk K S)

theorem t12_left (x : Localization.Away (extW P.u0 (P.t1 * P.t2) P.μ) →ₐ[K] K) :
    (x.comp (extK P.u0 (P.t1 * P.t2) P.μ)) (phiS P.μ P.ωr) ≠ 0 := by
  have e1 := extK_e P.u0 (P.t1 * P.t2) P.μ x
  rw [map_mul] at e1
  exact (numA_pt (phiS P.μ P.ωr) _).1 (left_ne_zero_of_mul e1)

theorem t12_right (x : Localization.Away (extW P.u0 (P.t1 * P.t2) P.μ) →ₐ[K] K) :
    (x.comp (extK P.u0 (P.t1 * P.t2) P.μ)) (psiS P.μ P.ωl) ≠ 0 := by
  have e1 := extK_e P.u0 (P.t1 * P.t2) P.μ x
  rw [map_mul] at e1
  exact (numA_pt (psiS P.μ P.ωl) _).1 (right_ne_zero_of_mul e1)

end PreChunk

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_CommH =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `CommH` (L22: the chunk group is commutative)

* `ChunkComm C`: the law of a strict group chunk is commutative at closed points, `m(a,b) = m(b,a)`.
* `lamB_eq_rhoB`, `H_comm_of_chunkComm`: then `λ_a = ρ_a` for every closed `a`, so the generators of `H` are central
  (every element of `H` commutes with every right translation, `H_comm_rhoB`) and `H` is commutative.
* `AffComm`, `chunkComm_toStrict`: commutativity of algebraic chunk data (`AffChunk`) at `K`-points passes to the
  strict chunk `toStrict`; `PreComm`, `affComm_toAff`: and from a `PreChunk` to its shrunken `toAff`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section Strict

end Strict

section Aff

variable {K : Type u} [Field K] {R : Type u} [CommRing R] [Algebra K R]

variable [IsAlgClosed K] [IsDomain R] [Algebra.FiniteType K R]

theorem chunkComm_toStrict (C : AffChunk K R) (hc : AffComm C) : ChunkComm C.toStrict := by
  show ∀ z z' : (jAway C.ω).opensRange, IsClosed {z.1} → IsClosed {z'.1} →
    pullback.fst (sR K R) (sR K R) z'.1 = pullback.snd (sR K R) (sR K R) z.1 →
    pullback.snd (sR K R) (sR K R) z'.1 = pullback.fst (sR K R) (sR K R) z.1 →
    ((jAway C.ω).isoOpensRange.inv ≫ Spec.map (CommRingCat.ofHom (C.μ : R →+* _))) z =
      ((jAway C.ω).isoOpensRange.inv ≫ Spec.map (CommRingCat.ofHom (C.μ : R →+* _))) z'
  intro z z' h h' e1 e2
  obtain ⟨x, hz, hi⟩ := exists_pt_jAway C.ω z h
  obtain ⟨x', hz', hi'⟩ := exists_pt_jAway C.ω z' h'
  rw [hz', hz, fst_jAway, snd_jAway] at e1
  rw [hz', hz, snd_jAway, fst_jAway] at e2
  exact (mS_apply C.ω C.μ z x hi).trans ((congrArg kpt (hc x x' (kpt_injective e1) (kpt_injective e2))).trans
    (mS_apply C.ω C.μ z' x' hi').symm)

end Aff

section Pre

end Pre

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_PicT =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicT` (L20: transports of additivity and rigidity)

* `chunkRigid_of_m`; `psiS ψ` reads a function on `K`-points of `R` on `Spec R` (`psiS_kpt`);
* `AffAdd`, `AffRigid` pass to `toStrict` (`chunkAdd_toStrict`, `rigid_toStrict`); `PreAdd`, `PreRigid` pass to
  the shrunken `toAff` (`affAdd_toAff`, `affRigid_toAff`, with `psiA`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section Strict

end Strict

section Aff

variable {K : Type u} [Field K] {R : Type u} [CommRing R] [Algebra K R] {A : Type*} [AddCommGroup A]

variable [IsAlgClosed K] [Algebra.FiniteType K R] [IsDomain R]

theorem chunkAdd_toStrict (C : AffChunk K R) {ψ : (R →ₐ[K] K) → A} (hψ : AffAdd C ψ) :
    ∀ z : C.toStrict.Ω, IsClosed {z.1} → psiS ψ (C.toStrict.m z) =
      psiS ψ (pullback.fst (sR K R) (sR K R) z.1) + psiS ψ (pullback.snd (sR K R) (sR K R) z.1) := by
  show ∀ z : (jAway C.ω).opensRange, IsClosed {z.1} →
    psiS ψ (((jAway C.ω).isoOpensRange.inv ≫ Spec.map (CommRingCat.ofHom (C.μ : R →+* _))) z) =
      psiS ψ (pullback.fst (sR K R) (sR K R) z.1) + psiS ψ (pullback.snd (sR K R) (sR K R) z.1)
  intro z hz
  obtain ⟨x, hz1, hi⟩ := exists_pt_jAway C.ω z hz
  rw [mS_apply C.ω C.μ z x hi, hz1, fst_jAway, snd_jAway, psiS_kpt, psiS_kpt, psiS_kpt]
  exact hψ x

theorem rigid_toStrict (C : AffChunk K R) {ψ : (R →ₐ[K] K) → A} (hψ : AffRigid C ψ) :
    ∀ w : C.toStrict.Ω, IsClosed {w.1} → ∀ y : Spec (.of R), IsClosed {y} →
      psiS ψ y = psiS ψ (C.toStrict.m w) → y = C.toStrict.m w := by
  show ∀ w : (jAway C.ω).opensRange, IsClosed {w.1} → ∀ y : Spec (.of R), IsClosed {y} →
    psiS ψ y = psiS ψ (((jAway C.ω).isoOpensRange.inv ≫ Spec.map (CommRingCat.ofHom (C.μ : R →+* _))) w) →
      y = ((jAway C.ω).isoOpensRange.inv ≫ Spec.map (CommRingCat.ofHom (C.μ : R →+* _))) w
  intro w hw y hy e
  obtain ⟨x, -, hi⟩ := exists_pt_jAway C.ω w hw
  obtain ⟨y', rfl⟩ := exists_kpt (K := K) y hy
  rw [mS_apply C.ω C.μ w x hi, psiS_kpt, psiS_kpt] at e
  rw [mS_apply C.ω C.μ w x hi]
  exact congrArg kpt (hψ x y' e)

end Aff

section Pre

end Pre

end RamanujanPetersson.JacComplete


end


