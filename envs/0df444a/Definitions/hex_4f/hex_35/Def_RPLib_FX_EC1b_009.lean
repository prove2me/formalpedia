-- Prove2me | Definitions.hex_4f.hex_35.Def_RPLib_FX_EC1b_009
-- name    : RPLib_FX_EC1b_009
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:21:51.245435+00:00
-- url     : https://prove2.me/theorems/4f3564b1-99fa-5c24-baff-e1a7a6e95a51
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 009
-- statement:
--   File 009 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1_AsmS`: S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`
--   * `S4.Def_RP_EtArith_C1_RelEPhi`: S4-EtArith-C1, R1c (RelEPhi): `Φ [E] = relE E` for ANY extension `0 → X₁ → E → Λ_{P¹} → 0`
--   * `S4.Def_RP_EtArith_C1b_S5c`: S4-EtArith-C1b, (S5) step (c): a stabiliser of `P_∞` on `K_U` gives a stabiliser of `primeInf`
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_ea.hex_95.Def_RPLib_FX_Lisse2D_064

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 009

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1_AsmS`: S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`
* `S4.Def_RP_EtArith_C1_RelEPhi`: S4-EtArith-C1, R1c (RelEPhi): `Φ [E] = relE E` for ANY extension `0 → X₁ → E → Λ_{P¹} → 0`
* `S4.Def_RP_EtArith_C1b_S5c`: S4-EtArith-C1b, (S5) step (c): a stabiliser of `P_∞` on `K_U` gives a stabiliser of `primeInf`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1_AsmS =====
section

/-!
# S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`

* `asm_gen`: the pure-algebra assembly step (`E₁ x₁ = [T p₀]`, `E₁ x₀ = [p₀]`, `E₂ [T p] = F (E₂ [p])`);
* `BdSigE`: the boundary hypothesis of `relE_sig` as a predicate;
* `hSA1`, `hηA1`, `bInf`: the boundary `{∞}` of `A¹ ⊆ P¹`;
* `f1A1`, `g1A1`, `zero1A1`, **`hS1A1`**: the `σ`-transported sequence `S₁` of `S₀` on `A¹` (typed as in `relE_sig`),
  `arithHc_clsA1`: `arithHc [S₀] = [S₁]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtArithA Polynomial

section Gen

variable {Λ X Y P M S : Type} [CommRing Λ] [AddCommGroup X] [Module Λ X] [AddCommGroup Y] [Module Λ Y]
  [Group P] [TopologicalSpace P] [AddCommGroup M] [Module Λ M]

/-- `(a ≫ F f) ≫ F g ≫ u = 0` when `f ≫ g = 0`. -/
theorem comp_zero_gen {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] {X₁ X₂ X₃ : C} {B B' : D} (a : B ⟶ F.obj X₁) (f : X₁ ⟶ X₂)
    (g : X₂ ⟶ X₃) (u : F.obj X₃ ⟶ B') (zero : f ≫ g = 0) : (a ≫ F.map f) ≫ F.map g ≫ u = 0 := by
  rw [Category.assoc, ← Functor.map_comp_assoc, zero, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]

end Gen

section GenB

end GenB

section A1

end A1

end RamanujanPetersson.EtArithC1

end


end

-- ===== S4.Def_RP_EtArith_C1_RelEPhi =====
section

/-!
# S4-EtArith-C1, R1c (RelEPhi): `Φ [E] = relE E` for ANY extension `0 → X₁ → E → Λ_{P¹} → 0`

* (any abelian category with enough injectives) `toInj`, `sOf`, `toPbHom`: a short exact `S` maps to the
  pull-back `pbSES (sOf hS)` of the injective presentation of `S.X₁` by a map that is the identity on the
  ends; **`extClass_eq_pb`**: `[S] = [pbSES (sOf hS)]`;
* `epsS_unique`, `isZero_bdX₁`; **`relD_eq_relE_of`**: `relD s = relE E` for any `RExt` `E` with a map
  `θ : E.X₂ ⟶ (pbSES s).X₂` over `Λ_{P¹}` compatible with the subobjects on `U`;
* `mkE`: an `RExt` with sub-object `X₁ = j_! j^* j_* G` (`aIso`); **`PhiHom_eq_relE`**:
  `PhiHom j K hG [S] = (mkE S).relE K hG`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq RamanujanPetersson.EtCompact.RelDat

universe w v u

section Gen

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] {S : ShortComplex C}
  (hS : S.ShortExact)

/-- `X₂ ⟶ I`, extending the injective hull `X₁ ⟶ I` along `f`. -/
def toInj : S.X₂ ⟶ Injective.under S.X₁ :=
  haveI := hS.mono_f
  Injective.factorThru (Injective.ι S.X₁) S.f

theorem f_toInj : S.f ≫ toInj hS = Injective.ι S.X₁ :=
  haveI := hS.mono_f
  Injective.comp_factorThru _ _

/-- The induced `X₃ ⟶ I/X₁`. -/
def sOf : S.X₃ ⟶ cokernel (Injective.ι S.X₁) :=
  (CokernelCofork.IsColimit.desc' hS.gIsCokernel (toInj hS ≫ cokernel.π _)
    (by rw [← Category.assoc, f_toInj, cokernel.condition])).1

theorem g_sOf : S.g ≫ sOf hS = toInj hS ≫ cokernel.π _ :=
  (CokernelCofork.IsColimit.desc' hS.gIsCokernel (toInj hS ≫ cokernel.π _)
    (by rw [← Category.assoc, f_toInj, cokernel.condition])).2

/-- The map of short complexes `S ⟶ pbSES (sOf hS)` (identity on the ends). -/
def toPbHom : S ⟶ pbSES (sOf hS) where
  τ₁ := 𝟙 _
  τ₂ := pullback.lift (toInj hS) S.g (g_sOf hS).symm
  τ₃ := 𝟙 _
  comm₁₂ := by
    apply pullback.hom_ext
    · simp only [pbSES, Category.assoc, pullback.lift_fst, Category.id_comp]
      exact (f_toInj hS).symm
    · simp only [pbSES, Category.assoc, pullback.lift_snd, Category.id_comp, S.zero]
  comm₂₃ := by simp only [pbSES, pullback.lift_snd, Category.comp_id]

theorem toPbHom_τ₂_snd : (toPbHom hS).τ₂ ≫ (pbSES (sOf hS)).g = S.g := pullback.lift_snd _ _ _

theorem toPbHom_f : S.f ≫ (toPbHom hS).τ₂ = (pbSES (sOf hS)).f := by
  have := (toPbHom hS).comm₁₂
  rw [show (toPbHom hS).τ₁ = 𝟙 _ from rfl, Category.id_comp] at this
  exact this.symm

variable [HasExt.{w} C]

/-- **`[S] = [pbSES (sOf hS)]`.** -/
theorem extClass_eq_pb : hS.extClass = (pbSES_shortExact (sOf hS)).extClass := by
  have := hS.extClass_naturality (pbSES_shortExact (sOf hS)) (toPbHom hS)
  rw [show (toPbHom hS).τ₁ = 𝟙 _ from rfl, show (toPbHom hS).τ₃ = 𝟙 _ from rfl, Ext.comp_mk₀_id,
    Ext.mk₀_id_comp] at this
  exact this

end Gen

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1b_S5c =====
section

/-!
# S4-EtArith-C1b, (S5) step (c): a stabiliser of `P_∞` on `K_U` gives a stabiliser of `primeInf`

`c1g_primeInf_stab`: a ring automorphism `ρ` of `K_U` that is `ι`-compatible with `ρ' ∈ π₁(𝔽_q(T))`, semilinear on the
chart algebra `k[X]` (through `mapEquiv τ`) and preserves the chart prime `P_∞`, gives `ρ' • primeInf = primeInf`.
`ρ` need not be `K`-linear (this is the arithmetic case `ρ = σ̃_φ ∘ h₀`).
`c1g_primeP1_stab`: the same for `primeP1` (chart algebra `iotaP1 j ∞` set up inside the proof), with the
stabiliser of `P_∞` supplied by an `S`-twisted stabiliser on the chart (`c1g_chartPrime_tw`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtPi1Geo RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenTr Polynomial CurveCoh Places
open scoped Pointwise

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

/-- A ring automorphism that is semilinear over `R` preserves integrality over `R`. -/
theorem c1g_isIntegral_semi {R M : Type} [CommRing R] [CommRing M] [Algebra R M] (ρ : M ≃+* M) (e : R ≃+* R)
    (h : ∀ a, ρ (algebraMap R M a) = algebraMap R M (e a)) {x : M} (hx : IsIntegral R x) : IsIntegral R (ρ x) := by
  obtain ⟨q, hq, hqx⟩ := hx
  refine ⟨q.map (e : R →+* R), hq.map _, ?_⟩
  have hc : (algebraMap R M).comp (e : R →+* R) = (ρ : M →+* M).comp (algebraMap R M) :=
    RingHom.ext fun a => (h a).symm
  rw [eval₂_map, hc, show ρ x = (ρ : M →+* M) x from rfl, ← hom_eval₂, hqx, map_zero]

section S5c

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  [Algebra (Polynomial k) (GenBr.genField A)] [Algebra (Polynomial k) K] [Algebra (Polynomial k) (maxUnram A K)]
  [IsScalarTower (Polynomial k) K (maxUnram A K)] [Algebra (Polynomial k) (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A))]
  (hΦ : ∀ a : Polynomial k, phiP1 j (P1.infPt k) (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) =
    algebraMap (Polynomial k) (SeparableClosure (GenBr.genField A)) a)
  (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra Fq k]
  (ι : maxUnram A K ≃+* MF Fq)
  (hgen : ∀ a : Polynomial k, IsIntegral (Rinf Fq (RatFunc Fq)) (ι (algebraMap (Polynomial k) (maxUnram A K) a)))
  (hev : ∀ s : Fq[X], ι (algebraMap (Polynomial k) (maxUnram A K) (s.map (algebraMap Fq k))) =
    algebraMap (Rinf Fq (RatFunc Fq)) (MF Fq) (phiR Fq s))

set_option synthInstance.maxHeartbeats 400000 in
/-- One inclusion: `b ∈ primeInf → ρ' • b ∈ primeInf`. -/
theorem c1g_primeInf_smul_mem (e : Polynomial k ≃+* Polynomial k) (he : ∀ P : Polynomial k, P.coeff 0 ≠ 0 → (e P).coeff 0 ≠ 0)
    (ρ : maxUnram A K ≃+* maxUnram A K) (ρ' : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hι : ∀ y, ι (ρ y) = ρ' (ι y))
    (hρa : ∀ a, ρ (algebraMap (Polynomial k) (maxUnram A K) a) = algebraMap (Polynomial k) (maxUnram A K) (e a))
    (hP : ∀ x x' : proChart A K (Polynomial k), (x' : maxUnram A K) = ρ x →
      (x ∈ chartPrime K j (P1.infPt k) hΦ ↔ x' ∈ chartPrime K j (P1.infPt k) hΦ))
    (b : BInf Fq) (hb : b ∈ primeInf K j hΦ Fq ι hgen hev) : ρ' • b ∈ primeInf K j hΦ Fq ι hgen hev := by
  unfold primeInf at hb ⊢
  obtain ⟨s, hs, x, hx, h⟩ := (mem_locIdealP _ _ _ _).1 hb
  let ρC : proChart A K (Polynomial k) → proChart A K (Polynomial k) :=
    fun c => ⟨ρ c, c1g_isIntegral_semi ρ e hρa c.2⟩
  have hf : ∀ c, fMap K Fq ι hgen (ρC c) = ρ' • fMap K Fq ι hgen c := fun c =>
    Subtype.ext (hι (c : maxUnram A K))
  refine (mem_locIdealP _ _ _ _).2 ⟨ρC s, ?_, ρC x, (hP x (ρC x) rfl).1 hx, ?_⟩
  · obtain ⟨P, hPm, rfl⟩ := hs
    exact ⟨e P, he P hPm, Subtype.ext (hρa P).symm⟩
  · rw [hf, hf, ← smul_mul', h]

set_option synthInstance.maxHeartbeats 400000 in
/-- **`ρ' • primeInf = primeInf`** for `ρ` as in `c1g_primeInf_smul_mem`, with `e = mapEquiv τ`. -/
theorem c1g_primeInf_stab (τ : k ≃+* k) (ρ : maxUnram A K ≃+* maxUnram A K)
    (ρ' : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (hι : ∀ y, ι (ρ y) = ρ' (ι y))
    (hρa : ∀ a, ρ (algebraMap (Polynomial k) (maxUnram A K) a) =
      algebraMap (Polynomial k) (maxUnram A K) (Polynomial.mapEquiv τ a))
    (hP : ∀ x x' : proChart A K (Polynomial k), (x' : maxUnram A K) = ρ x →
      (x ∈ chartPrime K j (P1.infPt k) hΦ ↔ x' ∈ chartPrime K j (P1.infPt k) hΦ)) :
    ρ' • primeInf K j hΦ Fq ι hgen hev = primeInf K j hΦ Fq ι hgen hev := by
  have hec : ∀ P : Polynomial k, (Polynomial.mapEquiv τ P).coeff 0 = τ (P.coeff 0) := fun P => by
    rw [Polynomial.mapEquiv_apply, Polynomial.coeff_map]
    rfl
  have he : ∀ P : Polynomial k, P.coeff 0 ≠ 0 → (Polynomial.mapEquiv τ P).coeff 0 ≠ 0 := fun P hP0 => by
    rw [hec]
    exact (map_ne_zero τ).2 hP0
  have he' : ∀ P : Polynomial k, P.coeff 0 ≠ 0 → ((Polynomial.mapEquiv τ).symm P).coeff 0 ≠ 0 := fun P hP0 h0 => by
    apply hP0
    rw [← (Polynomial.mapEquiv τ).apply_symm_apply P, hec, h0, map_zero]
  have hι' : ∀ y, ι (ρ.symm y) = ρ'⁻¹ (ι y) := fun y => by
    have h1 := hι (ρ.symm y)
    rw [RingEquiv.apply_symm_apply] at h1
    rw [h1, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hρa' : ∀ a, ρ.symm (algebraMap (Polynomial k) (maxUnram A K) a) =
      algebraMap (Polynomial k) (maxUnram A K) ((Polynomial.mapEquiv τ).symm a) := fun a => by
    have h1 := hρa ((Polynomial.mapEquiv τ).symm a)
    rw [RingEquiv.apply_symm_apply] at h1
    rw [← h1, RingEquiv.symm_apply_apply]
  have hP' : ∀ x x' : proChart A K (Polynomial k), (x' : maxUnram A K) = ρ.symm x →
      (x ∈ chartPrime K j (P1.infPt k) hΦ ↔ x' ∈ chartPrime K j (P1.infPt k) hΦ) := fun x x' hx =>
    (hP x' x (by rw [hx, RingEquiv.apply_symm_apply])).symm
  ext b
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  constructor
  · intro hb
    have h2 := c1g_primeInf_smul_mem K j hΦ Fq ι hgen hev _ he ρ ρ' hι hρa hP _ hb
    rwa [smul_inv_smul] at h2
  · exact c1g_primeInf_smul_mem K j hΦ Fq ι hgen hev _ he' ρ.symm ρ'⁻¹ hι' hρa' hP' b

end S5c

section S5cP

end S5cP

end RamanujanPetersson.Degeneration

end


end


