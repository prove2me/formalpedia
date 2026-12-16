-- Prove2me | Definitions.hex_40.hex_43.Def_RPLib_FX_EtCupB_004
-- name    : RPLib_FX_EtCupB_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T09:10:13.412947+00:00
-- url     : https://prove2.me/theorems/40436f1e-2558-5cea-b9c4-c6cf58818f24
-- title:
--   Duality for the cup pairing on the affine line, library file 004
-- statement:
--   File 004 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_Geo`: S4-EtCup-A, part 1: the diagonals of a compactification and of its square
--   * `S4.Def_RP_EtCupA_Diag`: S4-EtCup-A, part 2: restriction to the relative diagonal (DIAG)
--   * `S4.Def_RP_EtH2C_H2KCj`: S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family
--   * `S4.Def_RP_EtCupB_Phi`: S4-EtCup-B, file 11 (step A): a class with zero cup products, as a map into the Leray row
--   * `S4.Def_RP_EtCupB_Res`: S4-EtCup-B, file 17 (step F, coherence 1): restrictions of maps between extensions by zero
--   * `S4.Def_RP_EtArith_B2_ResLshU`: S4-EtArith-B2 (9) R5-B B2b: `lshResIso` in unit form (for `lshAdj` and for `lshPullAdj`)
--   * `S4.Def_RP_EtCupB_Rek`: S4-EtCup-B, file 18 (step F, coherence 2): the restriction of `kappaIso`
--   * `S4.Def_RP_EtCupB_Fub`: S4-EtCup-B, file 21 (step F, assembly 1): the restriction of `pP^*A ⊗ gW^*N` to `X ×_B X`
--   * `S4.Def_RP_EtCupB_Fmu`: S4-EtCup-B, file 22 (step F, assembly 2): the pairing on the restricted extension, unbundled
--   * `S4.Def_RP_EtCupB_Dgr`: S4-EtCup-B, file 19 (step F, coherence 3): mate calculus of a commutative square
--   * `S4.Def_RP_EtCupB_Dga`: S4-EtCup-B, file 20a (step F, coherence 4a): the diagonal map of extensions by zero, unbundled
--   * `S4.Def_RP_EtCupB_Dgs`: S4-EtCup-B, file 20b (step F, coherence 4b): the restriction of `diagD`
--   * `S4.Def_RP_EtCupB_Mua`: S4-EtCup-B, file 30b (step F, assembly 0): the restriction lemmas with the objects as variables
--   * `S4.Def_RP_EtCupB_Mub`: S4-EtCup-B, file 30c (step F, assembly 0b): `exists_mu` with every concrete object and map as a variable
--   * `S4.Def_RP_EtCupB_Key`: S4-EtCup-B, file 25 (step E, geometric 1): the transpose of `ext a ≫ keyIso⁻¹`
--   * `S4.Def_RP_EtCupB_Kmo`: S4-EtCup-B, file 28 (step E, geometric 3): the base change `bcF 1 1` along the key square is an isomorphism
--   * `S4.Def_RP_EtCupB_Thu`: S4-EtCup-B, file 30a (steps E + F): the inputs of the map `θ` for a class `v = s ≫ dl`
--   * `S4.Def_RP_EtCupB_Mug`: S4-EtCup-B, file 31 (step F, assembly 1): the pairing on the restricted extension, for a compactification
--   * `S4.Def_RP_EtArith_C1_AsmS`: S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`
--   * `S4.Def_RP_EtCupB_Win`: S4-EtCup-B, file 33 (step G): `W∞` gives `j_! M ≅ j_* M`
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_2c.hex_13.Def_RPLib_FX_EtCupA_025
import Definitions.hex_8e.hex_d5.Def_RPLib_FX_EtCupA_032
import Definitions.hex_c1.hex_a7.Def_RPLib_FX_EtCupA_052

/-!
# Duality for the cup pairing on the affine line, library file 004

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCupA_Geo`: S4-EtCup-A, part 1: the diagonals of a compactification and of its square
* `S4.Def_RP_EtCupA_Diag`: S4-EtCup-A, part 2: restriction to the relative diagonal (DIAG)
* `S4.Def_RP_EtH2C_H2KCj`: S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family
* `S4.Def_RP_EtCupB_Phi`: S4-EtCup-B, file 11 (step A): a class with zero cup products, as a map into the Leray row
* `S4.Def_RP_EtCupB_Res`: S4-EtCup-B, file 17 (step F, coherence 1): restrictions of maps between extensions by zero
* `S4.Def_RP_EtArith_B2_ResLshU`: S4-EtArith-B2 (9) R5-B B2b: `lshResIso` in unit form (for `lshAdj` and for `lshPullAdj`)
* `S4.Def_RP_EtCupB_Rek`: S4-EtCup-B, file 18 (step F, coherence 2): the restriction of `kappaIso`
* `S4.Def_RP_EtCupB_Fub`: S4-EtCup-B, file 21 (step F, assembly 1): the restriction of `pP^*A ⊗ gW^*N` to `X ×_B X`
* `S4.Def_RP_EtCupB_Fmu`: S4-EtCup-B, file 22 (step F, assembly 2): the pairing on the restricted extension, unbundled
* `S4.Def_RP_EtCupB_Dgr`: S4-EtCup-B, file 19 (step F, coherence 3): mate calculus of a commutative square
* `S4.Def_RP_EtCupB_Dga`: S4-EtCup-B, file 20a (step F, coherence 4a): the diagonal map of extensions by zero, unbundled
* `S4.Def_RP_EtCupB_Dgs`: S4-EtCup-B, file 20b (step F, coherence 4b): the restriction of `diagD`
* `S4.Def_RP_EtCupB_Mua`: S4-EtCup-B, file 30b (step F, assembly 0): the restriction lemmas with the objects as variables
* `S4.Def_RP_EtCupB_Mub`: S4-EtCup-B, file 30c (step F, assembly 0b): `exists_mu` with every concrete object and map as a variable
* `S4.Def_RP_EtCupB_Key`: S4-EtCup-B, file 25 (step E, geometric 1): the transpose of `ext a ≫ keyIso⁻¹`
* `S4.Def_RP_EtCupB_Kmo`: S4-EtCup-B, file 28 (step E, geometric 3): the base change `bcF 1 1` along the key square is an isomorphism
* `S4.Def_RP_EtCupB_Thu`: S4-EtCup-B, file 30a (steps E + F): the inputs of the map `θ` for a class `v = s ≫ dl`
* `S4.Def_RP_EtCupB_Mug`: S4-EtCup-B, file 31 (step F, assembly 1): the pairing on the restricted extension, for a compactification
* `S4.Def_RP_EtArith_C1_AsmS`: S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`
* `S4.Def_RP_EtCupB_Win`: S4-EtCup-B, file 33 (step G): `W∞` gives `j_! M ≅ j_* M`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_Geo =====
section

/-!
# S4-EtCup-A, part 1: the diagonals of a compactification and of its square

For `c : Cpt f` (`f : X ⟶ B`) and `cc := c.prod c : Cpt (pullback.snd f f ≫ f)`:
* `dg f := pullback.lift (𝟙 X) (𝟙 X) rfl : X ⟶ pullback f f` (the relative diagonal, typed with
  `pullback f f`: Mathlib's `pullback.diagonal f` has codomain `diagonalObj f`, and statements mixing
  `diagonalObj f` with `pullback f f` make kernel checks of instantiated coherence lemmas time out (s3));
  the generic lemmas take `[HasPullback f f]` (not `[HasPullbacks C]`), so that at schemes the instance is
  `Scheme.Pullback.instHasPullback` as in every other `pullback f f` (s4: a `HasPullbacks`-derived
  instance term in `dg f` makes the kernel time out on coherence statements),
  `dZ c := dg (c.i ≫ c.fbar) : c.Z ⟶ cc.Z`, `dP c := dg c.fbar : c.P ⟶ cc.P` (a closed immersion);
* `dX_j`: `Δ ≫ cc.j = c.j ≫ dZ`; `dZ_i`: `dZ ≫ cc.i = c.i ≫ dP`; `dP_fbar`: `dP ≫ cc.fbar = c.fbar`;
* `isPullback_dX`: the square `(Δ, c.j, cc.j, dZ)` is a pullback (`c.j` is a monomorphism);
  generic form `isPullback_diagonal_map`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtCompact

universe u

section Gen

end Gen

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

theorem ccJ_fst : (c.prod c).j ≫ pullback.fst (c.i ≫ c.fbar) (c.i ≫ c.fbar) = pullback.fst f f ≫ c.j :=
  pullback.lift_fst _ _ _

theorem ccJ_snd : (c.prod c).j ≫ pullback.snd (c.i ≫ c.fbar) (c.i ≫ c.fbar) = pullback.snd f f ≫ c.j :=
  pullback.lift_snd _ _ _

theorem dX_j : dg f ≫ (c.prod c).j = c.j ≫ dZ c := by
  have e : ∀ g : pullback f f ⟶ pullback (c.i ≫ c.fbar) (c.i ≫ c.fbar),
      g ≫ pullback.fst _ _ = pullback.fst f f ≫ c.j → g ≫ pullback.snd _ _ = pullback.snd f f ≫ c.j →
      dg f ≫ g = c.j ≫ dg (c.i ≫ c.fbar) := by
    intro g h1 h2
    apply pullback.hom_ext
    · rw [Category.assoc, h1, dg_fst_assoc, Category.assoc, dg_fst, Category.comp_id]
    · rw [Category.assoc, h2, dg_snd_assoc, Category.assoc, dg_snd, Category.comp_id]
  exact e _ (ccJ_fst c) (ccJ_snd c)

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Diag =====
section

/-!
# S4-EtCup-A, part 2: restriction to the relative diagonal (DIAG)

For `c : Cpt f` and `cc := c.prod c`, `cD c := c.pushAlong (dP c) cc.fbar (dP_fbar c) : Cpt f` is `c` with its
ambient pushed into `cc.P` along the diagonal `dP`. Then
* `diagP c E : cc.ext E ⟶ (cD c).ext (Δ^* E)` is `cc.i_*` of the unit `cc.j_!E ⟶ dZ_* dZ^* cc.j_!E`, followed by
  the base change `dZ^* cc.j_! E ≅ c.j_! Δ^* E` of the pullback square `isPullback_dX` and `dZ ≫ cc.i = c.i ≫ dP`;
* `ambIso c ι fbar' h q F : R^q (c.pushAlong ι fbar' h)_! F ≅ R^q c_! F` (independence of a closed change of
  ambient, as `Cpt.rshriekPushAlongIso`, but built from the derived closed core `EtArithA.core2` with `i = 𝟙 B`
  and `pushId`, whose base change is `core2_sigma_hom` + `bcCell_id`);
* **`diagRes c q E : R^q (f ×_B f)_! E ⟶ R^q f_! (Δ^* E)`** is `R^q cc.fbar_*` of `diagP`, followed by
  `ambIso c (dP c)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.EtMV

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-! Atomic instance terms: an instance argument applied to variables only is never abstracted into an
auxiliary `_proof_` constant by the definition elaborator, so the bodies below and later statements (with these
local instances) contain syntactically equal instance terms. -/

theorem isClosedImmersion_cci : IsClosedImmersion (c.prod c).i := inferInstance

attribute [local instance 2000] etale_cj isProper_ccfbar isClosedImmersion_cci
attribute [local instance 2100] etale_ccj

section Amb

end Amb

end RamanujanPetersson.EtCupA

end

end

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

end Cnj

section Re

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S S' : Type}
  (σ : S' ≃ S) (I : S → Subgroup G) (hρ : IsOpen (ρ.ker : Set G))

/-- Reindexing the boundary terms along `σ : S' ≃ S`. -/
abbrev reE : ((s' : S') → Z1 ρ (Γ ⊓ I (σ s'))) ≃ₗ[k] ((s : S) → Z1 ρ (Γ ⊓ I s)) :=
  LinearEquiv.piCongrLeft k (fun s => Z1 ρ (Γ ⊓ I s)) σ

theorem reE_symm_apply (x : (s : S) → Z1 ρ (Γ ⊓ I s)) (s' : S') : (reE ρ Γ σ I).symm x s' = x (σ s') := rfl

theorem cx1_re (p : Z1 ρ Γ × (S' → M)) : cx1 ρ Γ (fun s' => I (σ s')) hρ p =
    (reE ρ Γ σ I).symm (cx1 ρ Γ I hρ (p.1, fun s => p.2 (σ.symm s))) := by
  funext s'
  refine Subtype.ext (funext fun g => ?_)
  rw [reE_symm_apply, cx1_apply, cx1_apply]
  simp only [Equiv.symm_apply_apply]

theorem cx1_re' (p : Z1 ρ Γ × (S → M)) : (reE ρ Γ σ I).symm (cx1 ρ Γ I hρ p) =
    cx1 ρ Γ (fun s' => I (σ s')) hρ (p.1, fun s' => p.2 (σ s')) := by
  funext s'
  refine Subtype.ext (funext fun g => ?_)
  rw [reE_symm_apply, cx1_apply, cx1_apply]

/-- **`H2K` reindexing**: `H2K ρ Γ (I ∘ σ) ≃ₗ H2K ρ Γ I`. -/
def h2KRe : H2K ρ Γ (fun s' => I (σ s')) hρ ≃ₗ[k] H2K ρ Γ I hρ :=
  Submodule.Quotient.equiv _ _ (reE ρ Γ σ I) (by
    ext x
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      refine ⟨(p.1, fun s => p.2 (σ.symm s)), ?_⟩
      show cx1 ρ Γ I hρ (p.1, fun s => p.2 (σ.symm s)) = reE ρ Γ σ I (cx1 ρ Γ (fun s' => I (σ s')) hρ p)
      rw [cx1_re ρ Γ σ I hρ p, LinearEquiv.apply_symm_apply]
    · rintro ⟨p, rfl⟩
      refine ⟨cx1 ρ Γ (fun s' => I (σ s')) hρ (p.1, fun s' => p.2 (σ s')), ⟨_, rfl⟩, ?_⟩
      show reE ρ Γ σ I (cx1 ρ Γ (fun s' => I (σ s')) hρ (p.1, fun s' => p.2 (σ s'))) = cx1 ρ Γ I hρ p
      rw [← cx1_re' ρ Γ σ I hρ p, LinearEquiv.apply_symm_apply])

end Re

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtCupB_Phi =====
section

/-!
# S4-EtCup-B, file 11 (step A): a class with zero cup products, as a map into the Leray row

For `v : L ⟶ R¹f_!F` (`L` on the base with free closed stalks):
* `phiV v : G ⊗ f^*L ⟶ R¹pr2_!(F ⊠ G)`, `:= (G ◁ f^*v) ≫ swap ≫ kunRelIso⁻¹`;
* `diagD e : (c.prod c).ext (F ⊠ G) ⟶ dP_* (c.ext Λ)`, the restriction to the diagonal followed by `e : F ⊗ G ⟶ Λ`;
* **`cupGen_zero_row`**: if `(v ▷ _) ≫ cupGen … e = 0` (`tr` mono) then
  `R¹fbar_*(c.ext (phiV v) ≫ keyIso⁻¹) ≫ relRowIso⁻¹ ≫ R²(π_* fbar_*)(diagD e) = 0`
  (the hypothesis of step C, `row_strong`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA

section Alg

variable {A : Type*} [Category A]

/-- Algebra of `cupGen_zero`. -/
theorem phi_alg [Preadditive A] {LV VV VV' VL RNV RNL RK R2 T : A} (x : LV ⟶ VV) (kun : R2 ≅ VV) (sw : VV' ≅ VV) (sw0 : VL ≅ LV)
    (y : VL ⟶ VV') (hsw : sw0.hom ≫ x = y ≫ sw.hom) (pj : VV' ≅ RNV) (pj0 : VL ≅ RNL) (z : RNL ⟶ RNV)
    (hz : y ≫ pj.hom = pj0.hom ≫ z) (kr : RK ≅ RNV) (le : R2 ≅ RK) (hk : kun = le ≪≫ kr ≪≫ pj.symm ≪≫ sw)
    (t : R2 ⟶ T) (h0 : x ≫ kun.inv ≫ t = 0) :
    z ≫ kr.inv ≫ le.inv ≫ t = 0 := by
  rw [← cancel_epi pj0.hom, ← reassoc_of% hz, comp_zero]
  have h1 := congrArg (fun u => sw0.hom ≫ u) h0
  simp only [comp_zero, reassoc_of% hsw, hk, Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc] at h1
  exact h1

/-- Algebra of `diagRes_diagD`. -/
theorem diagD_alg {A B : Type*} [Category A] [Category B] (H : A ⥤ B) {x0 x1 x2 x3 : A} {y y' : B} (a : x0 ⟶ x1)
    (b : x1 ⟶ x2) (u : x2 ⟶ x3) (c2 : H.obj x2 ⟶ y) (c3 : H.obj x3 ⟶ y') (n : y ⟶ y')
    (h : c2 ≫ n = H.map u ≫ c3) : (H.map a ≫ H.map b ≫ c2) ≫ n = H.map (a ≫ b ≫ u) ≫ c3 := by
  simp only [Category.assoc, Functor.map_comp, h]

end Alg

attribute [local instance 2000] etale_cj isProper_ccfbar isClosedImmersion_cci
attribute [local instance 2100] etale_ccj

section Diag

variable {Λ : Type} [CommRing Λ] {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f) {F G : EtSh Λ X}

/-- **The restriction to the diagonal followed by `e`**, on the ambient schemes: `A = (F ⊠ G)_! ⟶ Δ_* (j_! Λ)`. -/
def diagD (e : F ⊗ G ⟶ unitSh Λ X) : (push (c.prod c).i Λ).obj ((lsh (c.prod c).j Λ).obj (boxT Λ F G)) ⟶
    (push (dP c) Λ).obj ((c.ext Λ).obj (unitSh Λ X)) :=
  diagP Λ c (boxT Λ F G) ≫ (c.extPushAlongIso (dP c) (c.prod c).fbar (dP_fbar c) _).hom ≫
    (push (dP c) Λ).map ((c.ext Λ).map (diagTens Λ F G ≫ e))

theorem diagRes_diagD (q : ℕ) (e : F ⊗ G ⟶ unitSh Λ X) :
    diagRes Λ c q (boxT Λ F G) ≫ (c.Rshriek Λ q).map (diagTens Λ F G ≫ e) =
      ((push (c.prod c).fbar Λ).rightDerived q).map (diagD c e) ≫
        (ambCore Λ (dP c) (c.prod c).fbar c.fbar (dP_fbar c) q ((c.ext Λ).obj (unitSh Λ X))).hom := by
  have h := ambCore_natural (dP c) (c.prod c).fbar c.fbar (dP_fbar c) q
    ((c.ext Λ).map (diagTens (f := f) Λ F G ≫ e))
  refine (congrArg (fun t => t ≫ (c.Rshriek Λ q).map (diagTens Λ F G ≫ e)) (diagRes_eq c q (boxT Λ F G))).trans ?_
  exact diagD_alg ((push (c.prod c).fbar Λ).rightDerived q) (diagP Λ c (boxT Λ F G))
    (c.extPushAlongIso (dP c) (c.prod c).fbar (dP_fbar c) _).hom _ _ _ _ h

end Diag

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] {X : Scheme.{0}} {f : X ⟶ S} [IsNoetherian X] [LocallyOfFiniteType (f ≫ gS)]
  (c : Cpt f) (hc : C2.IsTower K gS c.fbar) (F G : EtSh Λ X)
  (hF : ∀ q : ℕ, q ≠ 1 → IsZero ((c.Rshriek Λ q).obj F))
  (hM : FreeClosedStalks Λ ((c.Rshriek Λ 1).obj F)) (hG : FreeClosedStalks Λ G)

/-- The Leray isomorphism used in `kunIso`. -/
def lerK : ((c.prod c).Rshriek Λ (1 + 1)).obj (boxT Λ F G) ≅
    (c.Rshriek Λ 1).obj (((c.baseChange f).Rshriek Λ 1).obj (boxT Λ F G)) :=
  haveI : IsProper c.fbar := hc.isProper
  EtLeray.relLerayIso c c (c.i ≫ c.fbar ≫ gS)
    (fun x hx _ => kunGood Λ K p l hl m hΛ gS c hc c hc x hx) (boxT Λ F G) 1
    (fun q hq => isZero_kunRel Λ K p l hl m hΛ gS c hc F G hG q (hF q hq)) 1

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Res =====
section

/-!
# S4-EtCup-B, file 17 (step F, coherence 1): restrictions of maps between extensions by zero

For `e = j ≫ i : X ⟶ P` (`j` an open immersion):
* `rE j i e he G : e^* (i_* j_! G) ⟶ G` (`tauE` followed by the inverse unit), natural in `G`, an isomorphism when `i` is one;
* **`extW_rE`**, `extT_rE`: the restriction of `extW`, `extT q F v`;
* `extAdj_unit_rE`.
All statements are in unbundled variables (KERNEL RULE s16).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

section Alg

variable {A : Type*} [Category A]

theorem unit_gen {G0 G1 G2 : A} (u : G0 ⟶ G1) (t : G1 ⟶ G2) (w : G0 ⟶ G2) [IsIso w] (r : G1 ⟶ G0) (hr : r ≫ w = t)
    (h : u ≫ t = w) : u ≫ r = 𝟙 G0 := by
  rw [← cancel_mono w, Category.assoc, hr, h, Category.id_comp]

/-- Algebra of `extW_rE`. -/
theorem extRes_alg {E0 E1 E2 T1 T2 G1 G2 S0 S1 : A} (m1 : E0 ⟶ E1) (m2 : E1 ⟶ E2) (t1 : E1 ⟶ T1) (t2 : E2 ⟶ T2)
    (k : T1 ⟶ T2) (hnat : m2 ≫ t2 = t1 ≫ k) (u1 : G1 ⟶ T1) (u2 : G2 ⟶ T2) [IsIso u2] (v : G1 ⟶ G2)
    (hu : v ≫ u2 = u1 ≫ k) (s : E0 ⟶ S0) (p : S0 ⟶ S1) (κ : S1 ⟶ T1) (hex : m1 ≫ t1 = s ≫ p ≫ κ) (pu : G1 ⟶ S1)
    (hk : pu ≫ κ = u1) (r : S0 ⟶ G1) (hr : r ≫ pu = p) (r2 : E2 ⟶ G2) (hr2 : r2 ≫ u2 = t2) :
    (m1 ≫ m2) ≫ r2 = s ≫ r ≫ v := by
  rw [← cancel_mono u2]
  simp only [Category.assoc]
  rw [hr2, hnat, reassoc_of% hex, ← hr, hu, ← hk]
  simp only [Category.assoc]

end Alg

variable {Λ : Type} [CommRing Λ]

theorem isIso_lshU {X Z : Scheme.{0}} (j : X ⟶ Z) [hE : Etale j] [IsOpenImmersion j] (G : EtSh Λ X) :
    IsIso ((lshPullAdj j Λ).unit.app G) := by
  obtain rfl : hE = Etale.instOfIsOpenImmersion j := rfl
  exact EtArithP.isIso_lshPullAdj_unit j G

section RE

variable {X Z P : Scheme.{0}} (j : X ⟶ Z) [Etale j] [IsOpenImmersion j] (i : Z ⟶ P) (e : X ⟶ P) (he : e = j ≫ i)

/-- The restriction of `i_* j_! G` to `X`, identified with `G`. -/
def rE (G : EtSh Λ X) : (pull e Λ).obj ((push i Λ).obj ((lsh j Λ).obj G)) ⟶ G :=
  haveI := isIso_lshU (Λ := Λ) j G
  (cmp (tauE j i e he G) (inv ((lshPullAdj j Λ).unit.app G)) :)

theorem rE_unit (G : EtSh Λ X) : rE j i e he G ≫ (lshPullAdj j Λ).unit.app G = tauE j i e he G := by
  have := isIso_lshU (Λ := Λ) j G
  rw [rE, cmp_eq, Category.assoc, IsIso.inv_hom_id]
  exact Category.comp_id _

theorem rE_nat_alg {A : Type*} [Category A] {E1 E2 T1 T2 G1 G2 : A} (m : E1 ⟶ E2) (t1 : E1 ⟶ T1) (t2 : E2 ⟶ T2)
    (k : T1 ⟶ T2) (h1 : m ≫ t2 = t1 ≫ k) (u1 : G1 ⟶ T1) (u2 : G2 ⟶ T2) [IsIso u2] (a : G1 ⟶ G2) (h2 : a ≫ u2 = u1 ≫ k)
    (r1 : E1 ⟶ G1) (hr1 : r1 ≫ u1 = t1) (r2 : E2 ⟶ G2) (hr2 : r2 ≫ u2 = t2) : m ≫ r2 = r1 ≫ a := by
  rw [← cancel_mono u2, Category.assoc, Category.assoc, hr2, h1, h2, ← hr1, Category.assoc]

theorem rE_nat {G G' : EtSh Λ X} (a : G ⟶ G') :
    (pull e Λ).map ((push i Λ).map ((lsh j Λ).map a)) ≫ rE j i e he G' = rE j i e he G ≫ a := by
  have := isIso_lshU (Λ := Λ) j G'
  exact rE_nat_alg _ _ _ _ (tauE_nat j i e he a) _ ((lshPullAdj j Λ).unit.app G') a
    ((lshPullAdj j Λ).unit.naturality a) _ (rE_unit j i e he G) _ (rE_unit j i e he G')

theorem isIso_rE [IsIso i] (G : EtSh Λ X) : IsIso (rE j i e he G) := by
  have := isIso_lshU (Λ := Λ) j G
  have : IsIso (tauE j i e he G) := by
    rw [tauE_def]
    infer_instance
  rw [rE, cmp_eq]
  infer_instance

end RE

section ExtW

variable {X' X Z' Z P' P : Scheme.{0}} (gX : X' ⟶ X) (gZ : Z' ⟶ Z) (gP : P' ⟶ P)
  (j : X ⟶ Z) [hj : Etale j] [IsOpenImmersion j] (i : Z ⟶ P) [IsClosedImmersion i]
  (j' : X' ⟶ Z') [hj' : Etale j'] [IsOpenImmersion j'] (i' : Z' ⟶ P') [IsClosedImmersion i']
  (sqj : IsPullback gX j' j gZ) (sqi : IsPullback gZ i' i gP)
  (e : X ⟶ P) (he : e = j ≫ i) (e' : X' ⟶ P') (he' : e' = j' ≫ i') (w : e' ≫ gP = gX ≫ e)

/-- `extS_tau`, unbundled. -/
theorem extW_tau (G : EtSh Λ X) :
    (pull e' Λ).map ((pullPushSq sqi ((lsh j Λ).obj G)).hom ≫ (push i' Λ).map (pullLshSq sqj G).hom) ≫
        tauE j' i' e' he' ((pull gX Λ).obj G) =
      (Mate.sqQ (Λ := Λ) gX gP e e' w).hom.app ((push i Λ).obj ((lsh j Λ).obj G)) ≫
        (pull gX Λ).map (tauE j i e he G) ≫ kapE j j' gX gZ sqj.w G (pullLshSq sqj G) :=
  extTau_gen (pullAdj i Λ).counit (pullAdj i' Λ).counit (pullCompIso' Λ j i e he)
    (pullCompIso' Λ j' i' e' he') (bcCell Λ gZ gP i i' sqi.w.symm)
    (Mate.sqQ (Λ := Λ) gZ gP i i' sqi.w.symm) (Mate.sqQ (Λ := Λ) j' j gZ gX sqj.w)
    (Mate.sqQ (Λ := Λ) gX gP e e' w) G (pullLshSq sqj G) _ (by rw [pullPushSq_hom_eq])
    (bcCell_counit Λ gZ gP i i' sqi.w.symm ((lsh j Λ).obj G))
    (sqQ_pasteE j i j' i' gX gZ gP sqj.w sqi.w.symm e he e' he' w ((push i Λ).obj ((lsh j Λ).obj G))) _
    (kapE_def j j' gX gZ sqj.w G (pullLshSq sqj G)) _ (tauE_def j i e he G) _
    (tauE_def j' i' e' he' ((pull gX Λ).obj G))

theorem unit_kapW (G : EtSh Λ X) :
    (pull gX Λ).map ((lshPullAdj j Λ).unit.app G) ≫ kapE j j' gX gZ sqj.w G (pullLshSq sqj G) =
      (lshPullAdj j' Λ).unit.app ((pull gX Λ).obj G) := by
  obtain rfl : hj = Etale.instOfIsOpenImmersion j := rfl
  obtain rfl : hj' = Etale.instOfIsOpenImmersion j' := rfl
  exact unitKap_gen (lshPullAdj j Λ).unit (lshPullAdj j' Λ).unit (Mate.sqQ (Λ := Λ) j' j gZ gX sqj.w)
    (lshCell Λ j gZ gX j' sqj.w) G (pullLshSq sqj G) (pullLshSq_inv_eq sqj G)
    (RamanujanPetersson.EtArithP.unit_lshCell (Λ := Λ) j gZ gX j' sqj.w G) _
    (kapE_def j j' gX gZ sqj.w G (pullLshSq sqj G))

/-- **The restriction of `extW`.** -/
theorem extW_rE (F : EtSh Λ X) {F' : EtSh Λ X'} (v : (pull gX Λ).obj F ⟶ F') :
    (pull e' Λ).map (extW gX gZ gP j i j' i' sqj sqi F v) ≫ rE j' i' e' he' F' =
      (Mate.sqQ (Λ := Λ) gX gP e e' w).hom.app ((push i Λ).obj ((lsh j Λ).obj F)) ≫
        (pull gX Λ).map (rE j i e he F) ≫ v := by
  have := isIso_lshU (Λ := Λ) j' F'
  have h1 : (pull e' Λ).map (extW gX gZ gP j i j' i' sqj sqi F v) =
      (pull e' Λ).map ((pullPushSq sqi ((lsh j Λ).obj F)).hom ≫ (push i' Λ).map (pullLshSq sqj F).hom) ≫
        (pull e' Λ).map ((push i' Λ).map ((lsh j' Λ).map v)) := by
    rw [extW, cmp_eq, cmp_eq]
    exact Functor.map_comp _ _ _
  rw [h1]
  exact extRes_alg _ _ _ _ _ (tauE_nat j' i' e' he' v) _ _ v ((lshPullAdj j' Λ).unit.naturality v) _ _ _
    (extW_tau gX gZ gP j i j' i' sqj sqi e he e' he' w F) _ (unit_kapW gX gZ j j' sqj F) _
    (((pull gX Λ).map_comp _ _).symm.trans (congrArg (pull gX Λ).map (rE_unit j i e he F))) _
    (rE_unit j' i' e' he' F')

end ExtW

section ExtT

end ExtT

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtArith_B2_ResLshU =====
section

/-!
# S4-EtArith-B2 (9) R5-B B2b: `lshResIso` in unit form (for `lshAdj` and for `lshPullAdj`)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

section Lsh

end Lsh

section PullRes

end PullRes

section LshPull

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

theorem lshPullAdj_unit_eq {R : Type u} [CommRing R] (N : EtSh R U) :
    (lshPullAdj j R).unit.app N = (lshAdj j R).unit.app N ≫ (pullIsoRes j R).inv.app ((lsh j R).obj N) := by
  rfl

end LshPull

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtCupB_Rek =====
section

/-!
# S4-EtCup-B, file 18 (step F, coherence 2): the restriction of `kappaIso`

**`kapW_rE`**, `kappaIso_rE`: for `e = c.j ≫ c.i`, the restriction of `kappaIso : c.ext F ⊗ fbar^*L ≅ c.ext (F ⊗ f^*L)` to `X`
is `pullTensMap` followed by `rE F ⊗ (e^* fbar^* L ≅ f^* L)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

/-- Algebra of `kapW_rE`. -/
theorem kapRes_alg {D : Type*} [Category D] [MonoidalCategory D] {X0 X1 X2 X3 Y A1 A2 B1 B2 C1 G1 G2 E1 : D}
    (pc : X0 ⟶ X1) (p1 : X1 ⟶ X2) (p2 : X2 ⟶ A2 ⊗ B2) (pe : X0 ⟶ A1 ⊗ B1) (a : A1 ⟶ A2) (b : B1 ⟶ B2)
    (h : pc ≫ p1 ≫ p2 = pe ≫ (a ⊗ₘ b)) (ct : X2 ⟶ X3) (p3 : X3 ⟶ C1 ⊗ B2) [IsIso p3] (g : A2 ⟶ C1)
    (h2 : ct ≫ p3 = p2 ≫ (g ▷ B2)) (w : G1 ⟶ C1) [IsIso w] (k : B2 ⟶ G2) (x : X3 ⟶ Y) (un : G1 ⊗ G2 ⟶ Y) [IsIso un]
    (h3 : (w ▷ B2) ≫ inv p3 ≫ x = (G1 ◁ k) ≫ un) (r : A1 ⟶ G1) (hr : r ≫ w = a ≫ g) (m : X0 ⟶ E1) (t2 : E1 ⟶ Y)
    (ht : m ≫ t2 = pc ≫ p1 ≫ ct ≫ x) (r2 : E1 ⟶ G1 ⊗ G2) (hr2 : r2 ≫ un = t2) :
    m ≫ r2 = pe ≫ (r ⊗ₘ (b ≫ k)) := by
  have hx : x = p3 ≫ (inv w ▷ B2) ≫ (G1 ◁ k) ≫ un := by
    rw [← h3, ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp, IsIso.hom_inv_id_assoc]
  have hr' : r = a ≫ g ≫ inv w := by rw [← Category.assoc, ← hr, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [← cancel_mono un, Category.assoc, hr2, ht, hx, hr', reassoc_of% h2, reassoc_of% h]
  simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc]

variable {Λ : Type} [CommRing Λ]

/-- `ptm_pci` with the isomorphism as a variable (the kernel must not compare two proofs of one equation). -/
theorem ptm_aux {W X Y : Scheme.{0}} (g : W ⟶ X) (f : X ⟶ Y) (A B : EtSh Λ Y)
    (c : pull (g ≫ f) Λ ≅ pull f Λ ⋙ pull g Λ) (hc : c = pullCompIso Λ g f) :
    c.hom.app (A ⊗ B) ≫ (pull g Λ).map (pullTensMap Λ f A B) ≫
        pullTensMap Λ g ((pull f Λ).obj A) ((pull f Λ).obj B) =
      pullTensMap Λ (g ≫ f) A B ≫ (c.hom.app A ⊗ₘ c.hom.app B) := by
  subst hc
  exact pullTensMap_comp Λ g f A B

theorem ptm_aux2 {W X Y : Scheme.{0}} (g : W ⟶ X) (f : X ⟶ Y) (gf : W ⟶ Y) (e : gf = g ≫ f) (A B : EtSh Λ Y)
    (c : pull gf Λ ≅ pull f Λ ⋙ pull g Λ) (hc : c = pullCompIso' Λ g f gf e) :
    c.hom.app (A ⊗ B) ≫ (pull g Λ).map (pullTensMap Λ f A B) ≫
        pullTensMap Λ g ((pull f Λ).obj A) ((pull f Λ).obj B) =
      pullTensMap Λ gf A B ≫ (c.hom.app A ⊗ₘ c.hom.app B) := by
  subst e
  exact ptm_aux g f A B c (hc.trans (EtArithB2T.pullCompIso_eq' g f).symm)

theorem ptm_pci {W X Y : Scheme.{0}} (g : W ⟶ X) (f : X ⟶ Y) (gf : W ⟶ Y) (e : gf = g ≫ f) (A B : EtSh Λ Y) :
    (pullCompIso' Λ g f gf e).hom.app (A ⊗ B) ≫ (pull g Λ).map (pullTensMap Λ f A B) ≫
        pullTensMap Λ g ((pull f Λ).obj A) ((pull f Λ).obj B) =
      pullTensMap Λ gf A B ≫
        ((pullCompIso' Λ g f gf e).hom.app A ⊗ₘ (pullCompIso' Λ g f gf e).hom.app B) := by
  exact ptm_aux2 g f gf e A B _ rfl

section KapW

variable {X Z P : Scheme.{0}} (j : X ⟶ Z) [hj : Etale j] [IsOpenImmersion j] (i : Z ⟶ P) (e : X ⟶ P) (he : e = j ≫ i)

theorem unit_lam_alg {A B : Type*} [Category A] [Category B] {R P : A ⥤ B} (ι : P ⟶ R) (ρ : R ⟶ P) {G T : B} {L0 L1 : A} (l : L0 ⟶ L1) (u : G ⟶ R.obj L0) (u' : G ⟶ P.obj L0)
    (hu : u' = u ≫ ρ.app L0) (s : G ⟶ T) (p : T ⟶ P.obj L1) (h : u ≫ R.map l = s ≫ p ≫ ι.app L1) (t : P.obj L1 ⟶ P.obj L1)
    (ht : ι.app L1 ≫ ρ.app L1 = t) : u' ≫ P.map l = s ≫ p ≫ t := by
  rw [hu, Category.assoc, ← ρ.naturality l, reassoc_of% h, ht]

theorem unit_lam_pull (F : EtSh Λ X) (N : EtSh Λ Z) :
    (lshPullAdj j Λ).unit.app (F ⊗ (pull j Λ).obj N) ≫ (pull j Λ).map (lam j F N) =
      ((lshPullAdj j Λ).unit.app F ▷ (pull j Λ).obj N) ≫ inv (pullTensMap Λ j ((lsh j Λ).obj F) N) := by
  obtain rfl : hj = Etale.instOfIsOpenImmersion j := rfl
  have h := unit_lam j F N
  rw [lamMap] at h
  have h0 := unit_lam_alg (pullIsoRes j Λ).hom (pullIsoRes j Λ).inv (lam j F N) _ _
    (EtArithB2.lshPullAdj_unit_eq j (F ⊗ (pull j Λ).obj N)) _ _ h _ (Iso.hom_inv_id_app _ _)
  rw [EtArithB2.lshPullAdj_unit_eq]
  rw [EtArithB2.lshPullAdj_unit_eq] at h0
  exact h0.trans (congrArg (fun t => _ ≫ t) (Category.comp_id _))

/-- **The restriction of the projection formula map** (unbundled). -/
theorem kapW_rE (F : EtSh Λ X) (N0 : EtSh Λ P) {N2 : EtSh Λ X} (κ : (pull j Λ).obj ((pull i Λ).obj N0) ⟶ N2)
    (x : (lsh j Λ).obj F ⊗ (pull i Λ).obj N0 ⟶ (lsh j Λ).obj (F ⊗ N2))
    (hx : lam j F ((pull i Λ).obj N0) ≫ x = (lsh j Λ).map (F ◁ κ))
    (kap : (push i Λ).obj ((lsh j Λ).obj F) ⊗ N0 ⟶ (push i Λ).obj ((lsh j Λ).obj (F ⊗ N2)))
    (hk : kap = (projCell Λ i N0).app ((lsh j Λ).obj F) ≫ (push i Λ).map x) :
    (pull e Λ).map kap ≫ rE j i e he (F ⊗ N2) =
      pullTensMap Λ e ((push i Λ).obj ((lsh j Λ).obj F)) N0 ≫
        (rE j i e he F ⊗ₘ ((pullCompIso' Λ j i e he).hom.app N0 ≫ κ)) := by
  have := isIso_lshU (Λ := Λ) j F
  have := isIso_lshU (Λ := Λ) j (F ⊗ N2)
  have ha : (pull i Λ).map kap ≫ (pullAdj i Λ).counit.app ((lsh j Λ).obj (F ⊗ N2)) =
      pullTensMap Λ i ((push i Λ).obj ((lsh j Λ).obj F)) N0 ≫
        ((pullAdj i Λ).counit.app ((lsh j Λ).obj F) ▷ (pull i Λ).obj N0) ≫ x := by
    have n := (pullAdj i Λ).counit.naturality x
    simp only [Functor.id_map, Functor.comp_map] at n
    have hp := projCell_counit Λ i N0 ((lsh j Λ).obj F)
    rw [hk, Functor.map_comp, Category.assoc]
    refine (congrArg (fun t => _ ≫ t) n).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ x) hp).trans (Category.assoc _ _ _))
  have h3 : ((lshPullAdj j Λ).unit.app F ▷ (pull j Λ).obj ((pull i Λ).obj N0)) ≫
      inv (pullTensMap Λ j ((lsh j Λ).obj F) ((pull i Λ).obj N0)) ≫ (pull j Λ).map x =
        (F ◁ κ) ≫ (lshPullAdj j Λ).unit.app (F ⊗ N2) := by
    have n := (lshPullAdj j Λ).unit.naturality (F ◁ κ)
    simp only [Functor.id_map, Functor.comp_map] at n
    rw [← Category.assoc, ← unit_lam_pull, Category.assoc, ← Functor.map_comp, hx]
    exact n.symm
  have ht : (pull e Λ).map kap ≫ tauE j i e he (F ⊗ N2) =
      (pullCompIso' Λ j i e he).hom.app ((push i Λ).obj ((lsh j Λ).obj F) ⊗ N0) ≫
        (pull j Λ).map (pullTensMap Λ i ((push i Λ).obj ((lsh j Λ).obj F)) N0) ≫
          (pull j Λ).map ((pullAdj i Λ).counit.app ((lsh j Λ).obj F) ▷ (pull i Λ).obj N0) ≫ (pull j Λ).map x := by
    rw [tauE_map, ha, Functor.map_comp, Functor.map_comp]
  exact kapRes_alg _ _ _ _ _ _ (ptm_pci j i e he ((push i Λ).obj ((lsh j Λ).obj F)) N0) _ _ _
    (pullTensMap_natural_left Λ j ((pullAdj i Λ).counit.app ((lsh j Λ).obj F)) ((pull i Λ).obj N0)) _ κ _ _ h3 _
    ((rE_unit j i e he F).trans (tauE_def j i e he F)) _ _ ht _ (rE_unit j i e he (F ⊗ N2))

end KapW

/-- Algebra of `kappaE_pci`, isomorphisms as variables. -/
theorem kapE_alg {CB CP CX : Type*} [Category CB] [Category CP] [Category CX] {E S : CP ⥤ CX} {FB : CB ⥤ CP} (a a' : E ≅ S)
    (ha : a' = a) {Q Q' : CB ⥤ CX} (b : Q ≅ FB ⋙ E) (k : Q ≅ Q') (k' : Q' ≅ Q) (hk : k'.inv = k.hom) (L : CB)
    (κ : S.obj (FB.obj L) ≅ Q'.obj L) (hκ : κ = (a.app (FB.obj L)).symm ≪≫ (b.app L).symm ≪≫ k.app L)
    (p : Q' ≅ FB ⋙ E) (hp : p = k' ≪≫ b) : a'.hom.app (FB.obj L) ≫ κ.hom = p.inv.app L := by
  subst ha hκ hp
  simp [hk]

theorem pcInv {X Z : Scheme.{0}} {f f' : X ⟶ Z} (h : f = f') (h' : f' = f) :
    (pullCongr Λ h').inv = (pullCongr Λ h).hom := by
  subst h
  rfl

section Kappa

variable {K : Type} [Field K] [IsAlgClosed K] {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f)
  (gP : c.P ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gP]
  (e : X ⟶ c.P) (he : e = c.j ≫ c.i) (hf : f = e ≫ c.fbar)

/-- `kappaE_pci` with the isomorphisms as variables. -/
theorem kappaE_aux (L : EtSh Λ B) (a : pull e Λ ≅ pull c.i Λ ⋙ pull c.j Λ) (ha : a = pullCompIso' Λ c.j c.i e he)
    (p : pull f Λ ≅ pull c.fbar Λ ⋙ pull e Λ) (hp : p = pullCompIso' Λ e c.fbar f hf) :
    a.hom.app ((pull c.fbar Λ).obj L) ≫ (kappaE Λ c L).hom = p.inv.app L := by
  subst he
  exact kapE_alg (pullCompIso Λ c.j c.i) a (ha.trans (EtArithB2T.pullCompIso_eq' c.j c.i).symm)
    (pullCompIso Λ (c.j ≫ c.i) c.fbar) _ _ (pcInv (Λ := Λ) _ _) L _ (kappaE.eq_1 Λ c L) p hp

theorem kappaE_pci (L : EtSh Λ B) :
    (pullCompIso' Λ c.j c.i e he).hom.app ((pull c.fbar Λ).obj L) ≫ (kappaE Λ c L).hom =
      (pullCompIso' Λ e c.fbar f hf).inv.app L :=
  kappaE_aux c e he hf L _ rfl _ rfl

/-- **The restriction of `kappaIso`.** -/
theorem kappaIso_rE [Etale c.j] (F : EtSh Λ X) (L : EtSh Λ B)
    (kap : (push c.i Λ).obj ((lsh c.j Λ).obj F) ⊗ (pull c.fbar Λ).obj L ⟶
      (push c.i Λ).obj ((lsh c.j Λ).obj (F ⊗ (pull f Λ).obj L))) (hkap : kap = (kappaIso c gP F L).hom) :
    (pull e Λ).map kap ≫ rE c.j c.i e he (F ⊗ (pull f Λ).obj L) =
      pullTensMap Λ e ((push c.i Λ).obj ((lsh c.j Λ).obj F)) ((pull c.fbar Λ).obj L) ≫
        (rE c.j c.i e he F ⊗ₘ (pullCompIso' Λ e c.fbar f hf).inv.app L) := by
  have := isIso_lam c.j (c.i ≫ gP) F ((pull c.i Λ).obj ((pull c.fbar Λ).obj L))
  rw [← kappaE_pci c e he hf L]
  refine kapW_rE c.j c.i e he F ((pull c.fbar Λ).obj L) (kappaE Λ c L).hom
    (inv (lam c.j F ((pull c.i Λ).obj ((pull c.fbar Λ).obj L))) ≫ (lsh c.j Λ).map (F ◁ (kappaE Λ c L).hom))
    (IsIso.hom_inv_id_assoc _ _) kap ?_
  rw [hkap, kappaIso_hom]
  exact congrArg (fun t => _ ≫ t) ((push c.i Λ).map_comp _ _).symm

end Kappa

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Fub =====
section

/-!
# S4-EtCup-B, file 21 (step F, assembly 1): the restriction of `pP^*A ⊗ gW^*N` to `X ×_B X`

* `uT`: `jW^*(pP^*A ⊗ gW^*N) ≅ p1^*J^*A ⊗ p2^*N`, natural in `A`;
* **`lam_rE`**: the restriction of `(ex ▷ gW^*N) ≫ kap` (coherence (B'));
* `isIso_diagTens`, `diagTens_natL`.
All statements are unbundled.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

section Alg

variable {D : Type*} [Category D] [MonoidalCategory D]

/-- Algebra of `uT_nat`. -/
theorem uNat_alg {X1 X2 A1 A2 C1 C2 B G : D} (m : X1 ⟶ X2) (t1 : X1 ⟶ A1 ⊗ B) (t2 : X2 ⟶ A2 ⊗ B) (a : A1 ⟶ A2)
    (h : m ≫ t2 = t1 ≫ (a ▷ B)) (s1 : A1 ⟶ C1) (s2 : A2 ⟶ C2) (c : C1 ⟶ C2) (hs : a ≫ s2 = s1 ≫ c) (k : B ⟶ G) :
    m ≫ t2 ≫ (s2 ⊗ₘ k) = (t1 ≫ (s1 ⊗ₘ k)) ≫ (c ▷ G) := by
  rw [reassoc_of% h]
  simp only [MonoidalCategory.tensorHom_def, Category.assoc]
  rw [← comp_whiskerRight_assoc, hs, comp_whiskerRight_assoc, whisker_exchange]

/-- Algebra of `lam_rE`. -/
theorem lamRes_alg {X0 X1 X2 A1 A2 B G M1 M2 : D} (m : X0 ⟶ X1) (n : X1 ⟶ X2) (t1 : X0 ⟶ A1 ⊗ B) (t2 : X1 ⟶ A2 ⊗ B)
    (a : A1 ⟶ A2) (h : m ≫ t2 = t1 ≫ (a ▷ B)) (rG : X2 ⟶ M2 ⊗ G) (rF : A2 ⟶ M2) (k : B ⟶ G)
    (h2 : n ≫ rG = t2 ≫ (rF ⊗ₘ k)) (s : A1 ⟶ M1) (r : M1 ⟶ M2) (h1 : a ≫ rF = s ≫ r) :
    (m ≫ n) ≫ rG = (t1 ≫ (s ⊗ₘ k)) ≫ (r ▷ G) := by
  rw [Category.assoc, h2, reassoc_of% h]
  simp only [MonoidalCategory.tensorHom_def, Category.assoc]
  rw [← comp_whiskerRight_assoc, h1, comp_whiskerRight_assoc, whisker_exchange]

end Alg

variable {Λ : Type} [CommRing Λ]

section U

variable {XX X W P : Scheme.{0}} (p1 : XX ⟶ X) (p2 : XX ⟶ X) (pP : W ⟶ P) (gW : W ⟶ X) (J : X ⟶ P) (jW : XX ⟶ W)
  (w : jW ≫ pP = p1 ≫ J) (h : p2 = jW ≫ gW)

/-- `jW^*(pP^*A ⊗ gW^*N) ⟶ p1^*J^*A ⊗ p2^*N`. -/
def uT (A : EtSh Λ P) (N : EtSh Λ X) : (pull jW Λ).obj ((pull pP Λ).obj A ⊗ (pull gW Λ).obj N) ⟶
    (pull p1 Λ).obj ((pull J Λ).obj A) ⊗ (pull p2 Λ).obj N :=
  pullTensMap Λ jW ((pull pP Λ).obj A) ((pull gW Λ).obj N) ≫
    ((Mate.sqQ (Λ := Λ) p1 pP J jW w).hom.app A ⊗ₘ (pullCompIso' Λ jW gW p2 h).inv.app N)

instance isIso_uT (A : EtSh Λ P) (N : EtSh Λ X) : IsIso (uT p1 p2 pP gW J jW w h A N) := by
  rw [uT]
  infer_instance

theorem uT_nat {A A' : EtSh Λ P} (a : A ⟶ A') (N : EtSh Λ X) :
    (pull jW Λ).map ((pull pP Λ).map a ▷ (pull gW Λ).obj N) ≫ uT p1 p2 pP gW J jW w h A' N =
      uT p1 p2 pP gW J jW w h A N ≫ ((pull p1 Λ).map ((pull J Λ).map a) ▷ (pull p2 Λ).obj N) :=
  uNat_alg _ _ _ _ (pullTensMap_natural_left Λ jW ((pull pP Λ).map a) ((pull gW Λ).obj N)) _ _ _
    ((Mate.sqQ (Λ := Λ) p1 pP J jW w).hom.naturality a) _

/-- **The restriction of `(ex ▷ gW^*N) ≫ kap`.** -/
theorem lam_rE {MP : EtSh Λ P} {FW GW : EtSh Λ W} {M N : EtSh Λ X} (ex : (pull pP Λ).obj MP ⟶ FW)
    (kap : FW ⊗ (pull gW Λ).obj N ⟶ GW) (rF : (pull jW Λ).obj FW ⟶ (pull p1 Λ).obj M)
    (rG : (pull jW Λ).obj GW ⟶ (pull p1 Λ).obj M ⊗ (pull p2 Λ).obj N) (r : (pull J Λ).obj MP ⟶ M)
    (h1 : (pull jW Λ).map ex ≫ rF = (Mate.sqQ (Λ := Λ) p1 pP J jW w).hom.app MP ≫ (pull p1 Λ).map r)
    (h2 : (pull jW Λ).map kap ≫ rG = pullTensMap Λ jW FW ((pull gW Λ).obj N) ≫
      (rF ⊗ₘ (pullCompIso' Λ jW gW p2 h).inv.app N)) :
    (pull jW Λ).map ((ex ▷ (pull gW Λ).obj N) ≫ kap) ≫ rG =
      uT p1 p2 pP gW J jW w h MP N ≫ ((pull p1 Λ).map r ▷ (pull p2 Λ).obj N) := by
  rw [Functor.map_comp]
  exact lamRes_alg _ _ _ _ _ (pullTensMap_natural_left Λ jW ex ((pull gW Λ).obj N)) rG rF _ h2 _ _ h1

end U

section Dg

variable {S X : Scheme.{0}} {f : X ⟶ S}

instance isIso_diagFst (F : EtSh Λ X) : IsIso (diagFst (f := f) Λ F) := by
  rw [diagFst]
  infer_instance

instance isIso_diagSnd (F : EtSh Λ X) : IsIso (diagSnd (f := f) Λ F) := by
  rw [diagSnd]
  infer_instance

instance isIso_diagTens (F G : EtSh Λ X) : IsIso (diagTens (f := f) Λ F G) := by
  rw [diagTens]
  infer_instance

theorem diagFst_nat {G G' : EtSh Λ X} (φ : G ⟶ G') :
    (pull (dg f) Λ).map ((pull (pullback.fst f f) Λ).map φ) ≫ diagFst Λ G' = diagFst Λ G ≫ φ :=
  nat3_alg _ _ _ φ _ (diagFst.eq_1 Λ G) _ (diagFst.eq_1 Λ G')

/-- The restriction to the diagonal is natural in the first sheaf. -/
theorem diagTens_natL {F F' : EtSh Λ X} (φ : F ⟶ F') (G : EtSh Λ X) :
    (pull (dg f) Λ).map ((pull (pullback.fst f f) Λ).map φ ▷ (pull (pullback.snd f f) Λ).obj G) ≫ diagTens Λ F' G =
      diagTens Λ F G ≫ (φ ▷ G) :=
  uNat_alg _ _ _ _ (pullTensMap_natural_left Λ (dg f) ((pull (pullback.fst f f) Λ).map φ)
    ((pull (pullback.snd f f) Λ).obj G)) _ _ φ (diagFst_nat φ) _

end Dg

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Fmu =====
section

/-!
# S4-EtCup-B, file 22 (step F, assembly 2): the pairing on the restricted extension, unbundled

**`exists_mu`**: a map `θ : pP^*Y ⊗ gW^*N ⟶ hW^* dP_* L` extending `φ ≫ hW^*D` gives a pairing `J^*Y ⊗ N ⟶ Λ` on `X` whose
restriction to `J^*M_P ⊗ N` is `(r ▷ N) ≫ e` (`Δ^*`, the three restriction statements (B'), (A'), (A'') are hypotheses).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

section Alg

/-- Algebra of `exists_mu`: transposition along the diagonal. -/
theorem muT_alg {CW CY CX : Type*} [Category CW] [Category CY] [Category CX] (Jw : CW ⥤ CY) {Dg : CY ⥤ CX}
    {Dp : CX ⥤ CY} (adj : Dg ⊣ Dp) {t1 t2 h h' : CW} (ti : t1 ⟶ t2) (θ : t2 ⟶ h') (φ : t1 ⟶ h) (δ : h ⟶ h')
    (hθ : ti ≫ θ = φ ≫ δ) {b1 b2 E : CY} (u1 : Jw.obj t1 ⟶ b1) [IsIso u1] (u2 : Jw.obj t2 ⟶ b2) [IsIso u2] (bi : b1 ⟶ b2)
    (hu : Jw.map ti ≫ u2 = u1 ≫ bi) {Lx m1 m2 : CX} (κ : Jw.obj h' ⟶ Dp.obj Lx) (ρ : Jw.obj h ⟶ E) (x : Dg.obj E ⟶ Lx)
    (hκ : Jw.map δ ≫ κ = ρ ≫ adj.unit.app E ≫ Dp.map x) (r : b1 ⟶ E) (hφ : Jw.map φ ≫ ρ = u1 ≫ r) (d1 : Dg.obj b1 ⟶ m1)
    [IsIso d1] (d2 : Dg.obj b2 ⟶ m2) [IsIso d2] (mi : m1 ⟶ m2) (hd : Dg.map bi ≫ d2 = d1 ≫ mi) (y : m1 ⟶ Lx)
    (hy : Dg.map r ≫ x = d1 ≫ y) : ∃ μ : m2 ⟶ Lx, mi ≫ μ = y := by
  refine ⟨inv d2 ≫ Dg.map (inv u2 ≫ Jw.map θ ≫ κ) ≫ adj.counit.app Lx, ?_⟩
  have e1 : bi ≫ inv u2 ≫ Jw.map θ ≫ κ = r ≫ adj.unit.app E ≫ Dp.map x := by
    rw [← cancel_epi u1, ← reassoc_of% hu, IsIso.hom_inv_id_assoc, ← Jw.map_comp_assoc, hθ, Jw.map_comp, Category.assoc,
      hκ, reassoc_of% hφ]
  rw [← cancel_epi d1, ← reassoc_of% hd, IsIso.hom_inv_id_assoc, ← Dg.map_comp_assoc, e1, ← hy]
  simp

/-- Algebra of `exists_mu`: transport of (A''). -/
theorem muK_alg {CP CW CR CY : Type*} [Category CP] [Category CW] [Category CR] [Category CY] {Hw : CP ⥤ CW} {Jw : CW ⥤ CY}
    {Jp : CP ⥤ CR} {G : CR ⥤ CY} (s : Hw ⋙ Jw ⟶ Jp ⋙ G) {H : CR ⥤ CY} (i : G ⟶ H) {A A' : CP} (D : A ⟶ A') {E T : CR}
    (m : Jp.obj A' ⟶ T) (r : Jp.obj A ⟶ E) (z : E ⟶ T) (hD : Jp.map D ≫ m = r ≫ z) :
    Jw.map (Hw.map D) ≫ s.app A' ≫ G.map m ≫ i.app T = (s.app A ≫ G.map r ≫ i.app E) ≫ H.map z := by
  have n := s.naturality D
  simp only [Functor.comp_map] at n
  rw [reassoc_of% n, ← G.map_comp_assoc, hD, G.map_comp, Category.assoc, i.naturality]
  simp only [Category.assoc]

end Alg

variable {Λ : Type} [CommRing Λ]

/-- **The pairing on the restricted extension.** -/
theorem exists_mu {B X W P PP : Scheme.{0}} {f : X ⟶ B} (pP : W ⟶ P) (gW : W ⟶ X) (hW : W ⟶ PP) (dP : P ⟶ PP) (J : X ⟶ P)
    (JJ : pullback f f ⟶ PP) (jW : pullback f f ⟶ W) (gX : pullback f f ⟶ pullback f f) (hgX : gX = 𝟙 _)
    (w1 : jW ≫ pP = pullback.fst f f ≫ J) (h2 : pullback.snd f f = jW ≫ gW) (w3 : jW ≫ hW = gX ≫ JJ)
    (w4 : dg f ≫ JJ = J ≫ dP) {MP Y LP : EtSh Λ P} {M N L : EtSh Λ X} {A : EtSh Λ PP} {EW : EtSh Λ W} (e : M ⊗ N ⟶ L)
    (r : (pull J Λ).obj MP ⟶ M) (rL : (pull J Λ).obj LP ⟶ L) (rA : (pull JJ Λ).obj A ⟶ boxT Λ M N)
    (rW : (pull jW Λ).obj EW ⟶ boxT Λ M N) (φ₃ : (pull hW Λ).obj A ⟶ EW)
    (h3 : (pull jW Λ).map φ₃ ≫ rW = (Mate.sqQ (Λ := Λ) gX hW JJ jW w3).hom.app A ≫ (pull gX Λ).map rA ≫
      (idE Λ gX hgX).hom.app (boxT Λ M N))
    (lm : (pull pP Λ).obj MP ⊗ (pull gW Λ).obj N ⟶ EW)
    (hlm : (pull jW Λ).map lm ≫ rW = uT (pullback.fst f f) (pullback.snd f f) pP gW J jW w1 h2 MP N ≫
      ((pull (pullback.fst f f) Λ).map r ▷ (pull (pullback.snd f f) Λ).obj N))
    (D : A ⟶ (push dP Λ).obj LP)
    (hD : (pull JJ Λ).map D ≫ (bcCell Λ J JJ dP (dg f) w4).app LP ≫ (push (dg f) Λ).map rL =
      rA ≫ (pullAdj (dg f) Λ).unit.app (boxT Λ M N) ≫ (push (dg f) Λ).map (diagTens Λ M N ≫ e))
    (φ : (pull pP Λ).obj MP ⊗ (pull gW Λ).obj N ⟶ (pull hW Λ).obj A) (hφ : φ ≫ φ₃ = lm) (incl : MP ⟶ Y)
    (θ : (pull pP Λ).obj Y ⊗ (pull gW Λ).obj N ⟶ (pull hW Λ).obj ((push dP Λ).obj LP))
    (hθ : ((pull pP Λ).map incl ▷ (pull gW Λ).obj N) ≫ θ = φ ≫ (pull hW Λ).map D) :
    ∃ μ : (pull J Λ).obj Y ⊗ N ⟶ L, ((pull J Λ).map incl ▷ N) ≫ μ = (r ▷ N) ≫ e := by
  refine muT_alg (pull jW Λ) (pullAdj (dg f) Λ) _ θ φ _ hθ (uT (pullback.fst f f) (pullback.snd f f) pP gW J jW w1 h2 MP N)
    (uT (pullback.fst f f) (pullback.snd f f) pP gW J jW w1 h2 Y N)
    ((pull (pullback.fst f f) Λ).map ((pull J Λ).map incl) ▷ (pull (pullback.snd f f) Λ).obj N)
    (uT_nat _ _ pP gW J jW w1 h2 incl N)
    ((Mate.sqQ (Λ := Λ) gX hW JJ jW w3).hom.app ((push dP Λ).obj LP) ≫
      (pull gX Λ).map ((bcCell Λ J JJ dP (dg f) w4).app LP ≫ (push (dg f) Λ).map rL) ≫
        (idE Λ gX hgX).hom.app ((push (dg f) Λ).obj L))
    ((pull jW Λ).map φ₃ ≫ rW) (diagTens Λ M N ≫ e) ?_
    ((pull (pullback.fst f f) Λ).map r ▷ (pull (pullback.snd f f) Λ).obj N) ?_ (diagTens Λ ((pull J Λ).obj MP) N)
    (diagTens Λ ((pull J Λ).obj Y) N) _ (diagTens_natL ((pull J Λ).map incl) N) _ ?_
  · rw [h3]
    exact muK_alg (Mate.sqQ (Λ := Λ) gX hW JJ jW w3).hom (idE Λ gX hgX).hom D _ rA _ hD
  · rw [← Functor.map_comp_assoc, hφ]
    exact hlm
  · rw [← Category.assoc, diagTens_natL, Category.assoc]

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Dgr =====
section

/-!
# S4-EtCup-B, file 19 (step F, coherence 3): mate calculus of a commutative square

* `sqQ_symm`: the two `sqQ` of a square are inverse to each other;
* `bcCell_transpose`: base change of a transpose along `h` is a transpose along `h'`;
* `unit_bcCell_sq`: the unit of `dZ` pushed along `cci` is the unit of `dP` followed by the base change cell.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA
  RamanujanPetersson.EtPBC.EtMV

section Alg

/-- A component of a composite natural isomorphism that is the identity. -/
theorem app_hom_inv {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (α : F ≅ G) (β : G ≅ F) (h : β.hom = α.inv)
    (X : C) : α.hom.app X ≫ β.hom.app X = 𝟙 (F.obj X) := by
  rw [h]; exact Iso.hom_inv_id_app _ _

/-- Algebra of `bcCell_transpose`. -/
theorem transpose_alg {A B A' B' : Type*} [Category A] [Category B] [Category A'] [Category B'] {L : A ⥤ B} {R : B ⥤ A}
    (adj : L ⊣ R) {L' : A' ⥤ B'} {R' : B' ⥤ A'} (adj' : L' ⊣ R') (IY : A ⥤ A') (IX : B ⥤ B')
    (σ : IY ⋙ L' ⟶ L ⋙ IX) {Y : A} {C : B} (x : L.obj Y ⟶ C) (β : IY.obj (R.obj C) ⟶ R'.obj (IX.obj C))
    (hβ : β = adj'.unit.app (IY.obj (R.obj C)) ≫ R'.map (σ.app (R.obj C) ≫ IX.map (adj.counit.app C)))
    (σY : L'.obj (IY.obj Y) ⟶ IX.obj (L.obj Y)) (hσ : σY = σ.app Y) :
    IY.map (adj.unit.app Y ≫ R.map x) ≫ β = adj'.unit.app (IY.obj Y) ≫ R'.map (σY ≫ IX.map x) := by
  subst hσ
  have ht : L.map (adj.unit.app Y ≫ R.map x) ≫ adj.counit.app C = x := by simp
  have n1 := adj'.unit.naturality (IY.map (adj.unit.app Y ≫ R.map x))
  have n2 := σ.naturality (adj.unit.app Y ≫ R.map x)
  simp only [Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj] at n1 n2
  rw [hβ]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (fun s => s ≫ _) n1).trans ?_)
  rw [Category.assoc, ← Functor.map_comp]
  refine congrArg (fun s => adj'.unit.app (IY.obj Y) ≫ R'.map s) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (fun s => s ≫ _) n2).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (fun s => σ.app Y ≫ s) ?_)
  exact (IX.map_comp _ _).symm.trans (congrArg IX.map ht)

/-- Algebra of `unit_bcCell_sq`. -/
theorem unitBc_alg {PP P ZZ Z : Type*} [Category PP] [Category P] [Category ZZ] [Category Z] {L1 : ZZ ⥤ Z} {R1 : Z ⥤ ZZ}
    (a1 : L1 ⊣ R1) {L2 : PP ⥤ P} {R2 : P ⥤ PP} (a2 : L2 ⊣ R2) {Lc : P ⥤ Z} {Rc : Z ⥤ P} (ac : Lc ⊣ Rc)
    {Lcc : PP ⥤ ZZ} {Rcc : ZZ ⥤ PP} (acc : Lcc ⊣ Rcc) {L0 : PP ⥤ Z} {R0 : Z ⥤ PP} (a0 : L0 ⊣ R0)
    (π' : L0 ⟶ Lcc ⋙ L1) (π : L0 ⟶ L2 ⋙ Lc) (p' : R1 ⋙ Rcc ⟶ R0) (p : Rc ⋙ R2 ⟶ R0)
    (h' : conjugateEquiv (acc.comp a1) a0 π' = p') (h : conjugateEquiv (a2.comp ac) a0 π = p) (E : ZZ)
    (b : L2.obj (Rcc.obj E) ⟶ Rc.obj (L1.obj E)) (σ : Lc.obj (L2.obj (Rcc.obj E)) ⟶ L1.obj (Lcc.obj (Rcc.obj E)))
    (hb : Lc.map b ≫ ac.counit.app (L1.obj E) = σ ≫ L1.map (acc.counit.app E))
    (hσ : π.app (Rcc.obj E) ≫ σ = π'.app (Rcc.obj E)) :
    Rcc.map (a1.unit.app E) ≫ p'.app (L1.obj E) = a2.unit.app (Rcc.obj E) ≫ R2.map b ≫ p.app (L1.obj E) := by
  apply (a0.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, ← h', ← h]
  have e1 := conjugateEquiv_counit (acc.comp a1) a0 π' (L1.obj E)
  have e2 := conjugateEquiv_counit (a2.comp ac) a0 π (L1.obj E)
  have n1 := π'.naturality (Rcc.map (a1.unit.app E))
  have n2 := π.naturality (a2.unit.app (Rcc.obj E) ≫ R2.map b)
  have t1 : L1.map (Lcc.map (Rcc.map (a1.unit.app E))) ≫ L1.map (acc.counit.app (R1.obj (L1.obj E))) ≫
      a1.counit.app (L1.obj E) = L1.map (acc.counit.app E) := by
    have q := acc.counit.naturality (a1.unit.app E)
    simp only [Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj] at q
    rw [← L1.map_comp_assoc, q, L1.map_comp, Category.assoc, a1.left_triangle_components, Category.comp_id]
  have t2 : Lc.map (L2.map (a2.unit.app (Rcc.obj E) ≫ R2.map b)) ≫ Lc.map (a2.counit.app (Rc.obj (L1.obj E))) ≫
      ac.counit.app (L1.obj E) = Lc.map b ≫ ac.counit.app (L1.obj E) := by
    rw [← Lc.map_comp_assoc]
    congr 2
    simp
  simp only [Adjunction.comp_counit_app, Functor.comp_map, Functor.comp_obj, Functor.id_obj] at e1 e2 n1 n2
  rw [L0.map_comp, Category.assoc, e1, reassoc_of% n1, t1, ← Category.assoc (a2.unit.app _), L0.map_comp, Category.assoc, e2,
    reassoc_of% n2, t2, hb, reassoc_of% hσ]

end Alg

variable {Λ : Type} [CommRing Λ]

section Mates

variable {X Y Xs Ys : Scheme.{0}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (h : X ⟶ Y) (h' : Xs ⟶ Ys) (w : h' ≫ ιY = ιX ≫ h)

/-- The two `sqQ` of a square are inverse to each other. -/
theorem sqQ_symm (F : EtSh Λ Y) :
    (Mate.sqQ (Λ := Λ) ιX ιY h h' w).hom.app F ≫ (Mate.sqQ (Λ := Λ) h' h ιY ιX w.symm).hom.app F =
      𝟙 ((pull ιY Λ ⋙ pull h' Λ).obj F) := by
  exact app_hom_inv (Mate.sqQ (Λ := Λ) ιX ιY h h' w) (Mate.sqQ (Λ := Λ) h' h ιY ιX w.symm)
    (EtArithP.sqQ_flip_nt h ιY ιX h' w.symm) F

/-- `ιY^*` of a transpose along `h`, through the base change cell, is a transpose along `h'`. -/
theorem bcCell_transpose {A : EtSh Λ Y} {C : EtSh Λ X} (x : (pull h Λ).obj A ⟶ C) :
    (pull ιY Λ).map ((pullAdj h Λ).unit.app A ≫ (push h Λ).map x) ≫ (bcCell Λ ιX ιY h h' w).app C =
      (pullAdj h' Λ).unit.app ((pull ιY Λ).obj A) ≫
        (push h' Λ).map ((Mate.sqQ (Λ := Λ) ιX ιY h h' w).hom.app A ≫ (pull ιX Λ).map x) :=
  transpose_alg (pullAdj h Λ) (pullAdj h' Λ) (pull ιY Λ) (pull ιX Λ) (Mate.sqQ (Λ := Λ) ιX ιY h h' w).hom x _
    (bcCell_app Λ ιX ιY h h' w C) _ rfl

/-- The unit of `dZ` pushed along `cci`, through the base change cell. -/
theorem unit_bcCell_sq {Z P ZZ PP : Scheme.{0}} (ci : Z ⟶ P) (dZ : Z ⟶ ZZ) (dP : P ⟶ PP) (cci : ZZ ⟶ PP)
    (w : ci ≫ dP = dZ ≫ cci) (E : EtSh Λ ZZ) :
    (push cci Λ).map ((pullAdj dZ Λ).unit.app E) ≫
        (pushCompIso' Λ dZ cci (ci ≫ dP) w).hom.app ((pull dZ Λ).obj E) =
      (pullAdj dP Λ).unit.app ((push cci Λ).obj E) ≫ (push dP Λ).map ((bcCell Λ dZ dP cci ci w).app E) ≫
        (pushCompIso' Λ ci dP (ci ≫ dP) rfl).hom.app ((pull dZ Λ).obj E) := by
  refine unitBc_alg (pullAdj dZ Λ) (pullAdj dP Λ) (pullAdj ci Λ) (pullAdj cci Λ) (pullAdj (ci ≫ dP) Λ)
    (pullCompIso' Λ dZ cci (ci ≫ dP) w).hom (pullCompIso' Λ ci dP (ci ≫ dP) rfl).hom _ _ (conj_pullCompIso' dZ cci _ w)
    (conj_pullCompIso' ci dP _ rfl) E ((bcCell Λ dZ dP cci ci w).app E)
    ((Mate.sqQ (Λ := Λ) dZ dP cci ci w).hom.app ((push cci Λ).obj E)) (bcCell_counit Λ dZ dP cci ci w E) ?_
  rw [sqQ_hom_app_pc']
  exact Iso.hom_inv_id_app_assoc _ _ _

end Mates

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Dga =====
section

/-!
# S4-EtCup-B, file 20a (step F, coherence 4a): the diagonal map of extensions by zero, unbundled

* `diag_gen`: the composite defining `diagD` is the transpose along `dP` of an `extW`;
* `diag_rE_gen`: its restriction.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

variable {Λ : Type} [CommRing Λ]

/-- Algebra of `diag_gen`. -/
theorem unitExt_alg {C₀ C₁ C₂ D : Type*} [Category C₀] [Category C₁] [Category C₂] [Category D] (N : C₁ ⥤ D)
    (DZ : C₀ ⥤ C₁) (CI : C₀ ⥤ C₂) (DP : C₂ ⥤ D) (Q : C₀ ⥤ D) (p' : DZ ⋙ N ⟶ Q) (p q : CI ⋙ DP ≅ Q)
    (hpq : q.hom = p.hom) {E0 : C₁}
    {A B F : C₀} (u : E0 ⟶ DZ.obj A) (k : A ⟶ B) (l : B ⟶ F) {W : C₂} (U : N.obj E0 ⟶ DP.obj W) (b : W ⟶ CI.obj A)
    (h : N.map u ≫ p'.app A = U ≫ DP.map b ≫ q.hom.app A) (x : W ⟶ CI.obj F)
    (hx : x = (b ≫ CI.map k) ≫ CI.map l) :
    (N.map (u ≫ DZ.map k) ≫ p'.app B ≫ p.inv.app B) ≫ DP.map (CI.map l) = U ≫ DP.map x := by
  have n1 := p'.naturality k
  have n2 := p.inv.naturality k
  simp only [Functor.comp_map] at n1 n2
  have hi : p.hom.app A ≫ p.inv.app A = 𝟙 _ := Iso.hom_inv_id_app _ _
  subst hx
  rw [hpq] at h
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% n1, reassoc_of% n2, reassoc_of% h, reassoc_of% hi]

/-- Algebra of `diag_rE_gen`. -/
theorem diagRes_alg {A B : Type*} [Category A] [Category B] (PB : A ⥤ B) (PS : B ⥤ A) (η : 𝟭 A ⟶ PB ⋙ PS)
    {X0 E : A} {Y F : B} (r : X0 ⟶ E) (v : PB.obj E ⟶ F) (m : PB.obj X0 ⟶ Y) (r' : Y ⟶ F)
    (h : m ≫ r' = PB.map r ≫ v) {T : A} (t : X0 ⟶ T) (b : T ⟶ PS.obj Y) (ht : t ≫ b = η.app X0 ≫ PS.map m) :
    t ≫ b ≫ PS.map r' = r ≫ η.app E ≫ PS.map v := by
  have n := η.naturality r
  simp only [Functor.id_map, Functor.comp_map] at n
  rw [reassoc_of% ht, ← PS.map_comp, h, PS.map_comp, ← reassoc_of% n]

section Gen

variable {X Z P XX ZZ PP : Scheme.{0}} (dX : X ⟶ XX) (dZ : Z ⟶ ZZ) (dP : P ⟶ PP)
  (j : X ⟶ Z) [hj : Etale j] [IsOpenImmersion j] (ci : Z ⟶ P) [IsClosedImmersion ci]
  (jj : XX ⟶ ZZ) [hjj : Etale jj] [IsOpenImmersion jj] (cci : ZZ ⟶ PP) [IsClosedImmersion cci]
  (sqj : IsPullback dX j jj dZ) (sqi : IsPullback dZ ci cci dP)

theorem diag_gen (w : ci ≫ dP = dZ ≫ cci) (E : EtSh Λ XX) {F' : EtSh Λ X} (v : (pull dX Λ).obj E ⟶ F') :
    ((push cci Λ).map (CategoryStruct.comp (X := (lsh jj Λ).obj E) ((pullAdj dZ Λ).unit.app ((lsh jj Λ).obj E))
        ((push dZ Λ).map (pullLshSq sqj E).hom)) ≫
      (pushCompIso' Λ dZ cci (ci ≫ dP) w).hom.app ((lsh j Λ).obj ((pull dX Λ).obj E)) ≫
      (pushCompIso Λ ci dP).inv.app ((lsh j Λ).obj ((pull dX Λ).obj E))) ≫
        (push dP Λ).map ((push ci Λ).map ((lsh j Λ).map v)) =
    (pullAdj dP Λ).unit.app ((push cci Λ).obj ((lsh jj Λ).obj E)) ≫
      (push dP Λ).map (extW dX dZ dP jj cci j ci sqj sqi E v) := by
  obtain rfl : w = sqi.w.symm := rfl
  refine unitExt_alg (push cci Λ) (push dZ Λ) (push ci Λ) (push dP Λ) (push (ci ≫ dP) Λ)
    (pushCompIso' Λ dZ cci (ci ≫ dP) sqi.w.symm).hom (pushCompIso Λ ci dP) (pushCompIso' Λ ci dP (ci ≫ dP) rfl) ?_
    ((pullAdj dZ Λ).unit.app ((lsh jj Λ).obj E)) (pullLshSq sqj E).hom ((lsh j Λ).map v) _
    ((bcCell Λ dZ dP cci ci sqi.w.symm).app ((lsh jj Λ).obj E))
    (unit_bcCell_sq ci dZ dP cci sqi.w.symm ((lsh jj Λ).obj E)) _ ?_
  · simp [pushCompIso', RamanujanPetersson.EtLeray.pushCongr]
  · rw [extW, cmp_eq, cmp_eq, pullPushSq_hom_eq]

variable (e : X ⟶ P) (he : e = j ≫ ci) (ee : XX ⟶ PP) (hee : ee = jj ≫ cci) (w : dX ≫ ee = e ≫ dP)

theorem diag_rE_gen (E : EtSh Λ XX) {F' : EtSh Λ X} (v : (pull dX Λ).obj E ⟶ F') :
    (pull ee Λ).map ((pullAdj dP Λ).unit.app ((push cci Λ).obj ((lsh jj Λ).obj E)) ≫
        (push dP Λ).map (extW dX dZ dP jj cci j ci sqj sqi E v)) ≫
      (bcCell Λ e ee dP dX w).app ((push ci Λ).obj ((lsh j Λ).obj F')) ≫ (push dX Λ).map (rE j ci e he F') =
    rE jj cci ee hee E ≫ (pullAdj dX Λ).unit.app E ≫ (push dX Λ).map v := by
  refine diagRes_alg (pull dX Λ) (push dX Λ) (pullAdj dX Λ).unit (rE jj cci ee hee E) v
    ((Mate.sqQ (Λ := Λ) e ee dP dX w).hom.app ((push cci Λ).obj ((lsh jj Λ).obj E)) ≫
      (pull e Λ).map (extW dX dZ dP jj cci j ci sqj sqi E v)) (rE j ci e he F') ?_ _ _
    (bcCell_transpose e ee dP dX w (extW dX dZ dP jj cci j ci sqj sqi E v))
  rw [Category.assoc, extW_rE dX dZ dP jj cci j ci sqj sqi ee hee e he w.symm E v]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) (sqQ_symm e ee dP dX w _)).trans
    (Category.id_comp _))

end Gen

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Dgs =====
section

/-!
# S4-EtCup-B, file 20b (step F, coherence 4b): the restriction of `diagD`

For `c.i` and `cc.i` isomorphisms (`cc = c.prod c`), `J = c.j ≫ c.i`, `JJ = cc.j ≫ cc.i`:
* **`diagD_eq`**: `diagD c e` is the transpose along `dP c` of an `extW`;
* **`diagD_rE`**: the restriction of `diagD c e` along `JJ` is `rE ≫ unit ≫ Δ_*(diagTens ≫ e)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

variable {Λ : Type} [CommRing Λ]

attribute [local instance 2000] etale_cj isProper_ccfbar isClosedImmersion_cci
attribute [local instance 2100] etale_ccj

section Diag

variable {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f) {F G : EtSh Λ X}
  (sqi : IsPullback (dZ c) c.i (c.prod c).i (dP c))

/-- **`diagD` as a transpose.** -/
theorem diagD_eq (e : F ⊗ G ⟶ unitSh Λ X) :
    diagD c e = (pullAdj (dP c) Λ).unit.app ((push (c.prod c).i Λ).obj ((lsh (c.prod c).j Λ).obj (boxT Λ F G))) ≫
      (push (dP c) Λ).map (extW (dg f) (dZ c) (dP c) (c.prod c).j (c.prod c).i c.j c.i (isPullback_dX c) sqi
        (boxT Λ F G) (diagTens Λ F G ≫ e)) := by
  refine Eq.trans ?_ (diag_gen (dg f) (dZ c) (dP c) c.j c.i (c.prod c).j (c.prod c).i (isPullback_dX c) sqi
    (dZ_i c).symm (boxT Λ F G) (diagTens Λ F G ≫ e))
  rw [← diagP_ext, diagD, Category.assoc]
  rfl

include sqi in
/-- **The restriction of `diagD`** to `X ×_B X`. -/
theorem diagD_rE (e : F ⊗ G ⟶ unitSh Λ X) (J : X ⟶ c.P) (hJ : J = c.j ≫ c.i) (JJ : pullback f f ⟶ (c.prod c).P)
    (hJJ : JJ = (c.prod c).j ≫ (c.prod c).i) (w : dg f ≫ JJ = J ≫ dP c) :
    (pull JJ Λ).map (diagD c e) ≫
        (bcCell Λ J JJ (dP c) (dg f) w).app ((push c.i Λ).obj ((lsh c.j Λ).obj (unitSh Λ X))) ≫
          (push (dg f) Λ).map (rE c.j c.i J hJ (unitSh Λ X)) =
      rE (c.prod c).j (c.prod c).i JJ hJJ (boxT Λ F G) ≫ (pullAdj (dg f) Λ).unit.app (boxT Λ F G) ≫
        (push (dg f) Λ).map (diagTens Λ F G ≫ e) := by
  rw [diagD_eq c sqi e]
  exact diag_rE_gen (dg f) (dZ c) (dP c) c.j c.i (c.prod c).j (c.prod c).i (isPullback_dX c) sqi J hJ JJ hJJ w
    (boxT Λ F G) (diagTens Λ F G ≫ e)

end Diag

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Mua =====
section

/-!
# S4-EtCup-B, file 30b (step F, assembly 0): the restriction lemmas with the objects as variables

KERNEL: `c.ext Λ` unfolds to `lsh c.j Λ ⋙ push c.i Λ`; below `.app` the kernel cannot afford that conversion. Here the objects
`A, EW, LP, …` are variables with equations (`subst` in the proof), the maps come with `HEq`; the caller passes `rfl`, `HEq.rfl`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

variable {Λ : Type} [CommRing Λ]

attribute [local instance 2000] etale_cj isProper_ccfbar isClosedImmersion_cci
attribute [local instance 2100] etale_ccj

/-- `extW_rE` with the objects as variables. -/
theorem extW_rE_gen {X' X Z' Z P' P : Scheme.{0}} (gX : X' ⟶ X) (gZ : Z' ⟶ Z) (gP : P' ⟶ P)
    (j : X ⟶ Z) [Etale j] [IsOpenImmersion j] (i : Z ⟶ P) [IsClosedImmersion i] (j' : X' ⟶ Z') [Etale j'] [IsOpenImmersion j']
    (i' : Z' ⟶ P') [IsClosedImmersion i']
    (sqj : IsPullback gX j' j gZ) (sqi : IsPullback gZ i' i gP) (e : X ⟶ P) (he : e = j ≫ i) (e' : X' ⟶ P')
    (he' : e' = j' ≫ i') (w : e' ≫ gP = gX ≫ e) (F : EtSh Λ X) {F' : EtSh Λ X'} (v : (pull gX Λ).obj F ⟶ F')
    {A : EtSh Λ P} (hA : A = (push i Λ).obj ((lsh j Λ).obj F)) {EW : EtSh Λ P'}
    (hE : EW = (push i' Λ).obj ((lsh j' Λ).obj F')) (φ : (pull gP Λ).obj A ⟶ EW)
    (hφ : HEq φ (extW gX gZ gP j i j' i' sqj sqi F v)) (r : (pull e Λ).obj A ⟶ F) (hr : HEq r (rE j i e he F))
    (r' : (pull e' Λ).obj EW ⟶ F') (hr' : HEq r' (rE j' i' e' he' F')) :
    (pull e' Λ).map φ ≫ r' = (Mate.sqQ (Λ := Λ) gX gP e e' w).hom.app A ≫ (pull gX Λ).map r ≫ v := by
  subst hA hE
  obtain rfl := eq_of_heq hφ
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq hr'
  exact extW_rE gX gZ gP j i j' i' sqj sqi e he e' he' w F v

/-- `kappaIso_rE` with the objects as variables. -/
theorem kappa_rE_gen {K : Type} [Field K] [IsAlgClosed K] {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f)
    (gP : c.P ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gP] (e : X ⟶ c.P) (he : e = c.j ≫ c.i) (hf : f = e ≫ c.fbar)
    (F : EtSh Λ X) (L : EtSh Λ B) {FW : EtSh Λ c.P} (hF : FW = (push c.i Λ).obj ((lsh c.j Λ).obj F)) {GW : EtSh Λ c.P}
    (hG : GW = (push c.i Λ).obj ((lsh c.j Λ).obj (F ⊗ (pull f Λ).obj L))) (kap : FW ⊗ (pull c.fbar Λ).obj L ⟶ GW)
    (hkap : HEq kap (kappaIso c gP F L).hom) (r : (pull e Λ).obj FW ⟶ F) (hr : HEq r (rE c.j c.i e he F))
    (r' : (pull e Λ).obj GW ⟶ F ⊗ (pull f Λ).obj L) (hr' : HEq r' (rE c.j c.i e he (F ⊗ (pull f Λ).obj L))) :
    (pull e Λ).map kap ≫ r' = pullTensMap Λ e FW ((pull c.fbar Λ).obj L) ≫
        (r ⊗ₘ (pullCompIso' Λ e c.fbar f hf).inv.app L) := by
  subst hF hG
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq hr'
  exact kappaIso_rE c gP e he hf F L kap (eq_of_heq hkap)

section Diag

variable {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f) {F G : EtSh Λ X}

/-- `diagD_rE` with the objects as variables. -/
theorem diagD_rE_gen (sqi : IsPullback (dZ c) c.i (c.prod c).i (dP c)) (e : F ⊗ G ⟶ unitSh Λ X) (J : X ⟶ c.P)
    (hJ : J = c.j ≫ c.i) (JJ : pullback f f ⟶ (c.prod c).P) (hJJ : JJ = (c.prod c).j ≫ (c.prod c).i)
    (w : dg f ≫ JJ = J ≫ dP c) {A : EtSh Λ (c.prod c).P}
    (hA : A = (push (c.prod c).i Λ).obj ((lsh (c.prod c).j Λ).obj (boxT Λ F G))) {LP : EtSh Λ c.P}
    (hL : LP = (push c.i Λ).obj ((lsh c.j Λ).obj (unitSh Λ X))) (D : A ⟶ (push (dP c) Λ).obj LP) (hD : HEq D (diagD c e))
    (rA : (pull JJ Λ).obj A ⟶ boxT Λ F G) (hrA : HEq rA (rE (c.prod c).j (c.prod c).i JJ hJJ (boxT Λ F G)))
    (rL : (pull J Λ).obj LP ⟶ unitSh Λ X) (hrL : HEq rL (rE c.j c.i J hJ (unitSh Λ X))) :
    (pull JJ Λ).map D ≫ (bcCell Λ J JJ (dP c) (dg f) w).app LP ≫ (push (dg f) Λ).map rL =
      rA ≫ (pullAdj (dg f) Λ).unit.app (boxT Λ F G) ≫ (push (dg f) Λ).map (diagTens Λ F G ≫ e) := by
  subst hA hL
  obtain rfl := eq_of_heq hrA
  obtain rfl := eq_of_heq hrL
  have h : D = diagD c e := eq_of_heq hD
  rw [h]
  exact diagD_rE c sqi e J hJ JJ hJJ w

end Diag

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Mub =====
section

/-!
# S4-EtCup-B, file 30c (step F, assembly 0b): `exists_mu` with every concrete object and map as a variable

The squares, the sheaves and the maps are variables with equations / `HEq`; a caller passes `rfl`, `HEq.rfl`.
* `extW_rE_ex`: `extW_rE_gen` with the target restriction `rE` as an existential variable;
* **`exists_mu_gen`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

variable {Λ : Type} [CommRing Λ]

attribute [local instance 2000] etale_cj isProper_ccfbar isClosedImmersion_cci
attribute [local instance 2100] etale_ccj

/-- `rE` on an object given by an equation. -/
theorem exists_rE {X Z P : Scheme.{0}} (j : X ⟶ Z) [Etale j] [IsOpenImmersion j] (i : Z ⟶ P) [IsClosedImmersion i]
    (e : X ⟶ P) (he : e = j ≫ i) (F : EtSh Λ X) {A : EtSh Λ P} (hA : A = (push i Λ).obj ((lsh j Λ).obj F)) :
    ∃ r : (pull e Λ).obj A ⟶ F, HEq r (rE j i e he F) := by
  subst hA
  exact ⟨_, HEq.rfl⟩

variable {K : Type} [Field K] [IsAlgClosed K] {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f) (cW : Cpt (pullback.snd f f))
  (gK : cW.P ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gK]

/-- **The pairing on the restricted extension**, every concrete object a variable. -/
theorem exists_mu_gen (sqd : IsPullback (dZ c) c.i (c.prod c).i (dP c)) {gX1 : pullback f f ⟶ X} (hg1 : gX1 = pullback.fst f f) {gZ1 : cW.Z ⟶ c.Z} {pP : cW.P ⟶ c.P}
    (sqj1 : IsPullback gX1 cW.j c.j gZ1) (sqi1 : IsPullback gZ1 cW.i c.i pP) {gX : pullback f f ⟶ pullback f f}
    (hgX : gX = 𝟙 _) {gZ3 : cW.Z ⟶ (c.prod c).Z} {hW : cW.P ⟶ (c.prod c).P} (sqj3 : IsPullback gX cW.j (c.prod c).j gZ3)
    (sqi3 : IsPullback gZ3 cW.i (c.prod c).i hW) {J : X ⟶ c.P} (hJ : J = c.j ≫ c.i)
    {F G : EtSh Λ X} (e : F ⊗ G ⟶ unitSh Λ X) {MP Y LP : EtSh Λ c.P} (hMP : MP = (push c.i Λ).obj ((lsh c.j Λ).obj F))
    (hLP : LP = (push c.i Λ).obj ((lsh c.j Λ).obj (unitSh Λ X))) {E F1 : EtSh Λ (pullback f f)} (hE : E = boxT Λ F G)
    (hF1 : F1 = (pull (pullback.fst f f) Λ).obj F) {A : EtSh Λ (c.prod c).P}
    (hA : A = (push (c.prod c).i Λ).obj ((lsh (c.prod c).j Λ).obj E)) {FW EW : EtSh Λ cW.P}
    (hFW : FW = (push cW.i Λ).obj ((lsh cW.j Λ).obj F1)) (hEW : EW = (push cW.i Λ).obj ((lsh cW.j Λ).obj E))
    {v1 : (pull gX1 Λ).obj F ⟶ F1} (hv1 : HEq v1 (𝟙 F1)) (ex : (pull pP Λ).obj MP ⟶ FW)
    (hex : HEq ex (extW gX1 gZ1 pP c.j c.i cW.j cW.i sqj1 sqi1 F v1)) (kap : FW ⊗ (pull cW.fbar Λ).obj G ⟶ EW)
    (hkap : HEq kap (kappaIso cW gK F1 G).hom) {v3 : (pull gX Λ).obj E ⟶ E} (hv3 : v3 = (idE Λ gX hgX).hom.app E)
    (φ₃ : (pull hW Λ).obj A ⟶ EW) (hφ₃ : HEq φ₃ (extW gX gZ3 hW (c.prod c).j (c.prod c).i cW.j cW.i sqj3 sqi3 E v3))
    (D : A ⟶ (push (dP c) Λ).obj LP) (hD : HEq D (diagD c e)) (r : (pull J Λ).obj MP ⟶ F) (hr : HEq r (rE c.j c.i J hJ F))
    (φ : (pull pP Λ).obj MP ⊗ (pull cW.fbar Λ).obj G ⟶ (pull hW Λ).obj A)
    (hφ : φ ≫ φ₃ = (ex ▷ (pull cW.fbar Λ).obj G) ≫ kap) (incl : MP ⟶ Y)
    (θ : (pull pP Λ).obj Y ⊗ (pull cW.fbar Λ).obj G ⟶ (pull hW Λ).obj ((push (dP c) Λ).obj LP))
    (hθ : ((pull pP Λ).map incl ▷ (pull cW.fbar Λ).obj G) ≫ θ = φ ≫ (pull hW Λ).map D) :
    ∃ μ : (pull J Λ).obj Y ⊗ G ⟶ unitSh Λ X, ((pull J Λ).map incl ▷ G) ≫ μ = (r ▷ G) ≫ e := by
  subst hg1 hF1 hE hv3
  obtain rfl := eq_of_heq hv1
  have w1 : (cW.j ≫ cW.i) ≫ pP = pullback.fst f f ≫ J := by
    rw [hJ, Category.assoc, ← sqi1.w, ← Category.assoc, ← sqj1.w, Category.assoc]
  have h2 : pullback.snd f f = (cW.j ≫ cW.i) ≫ cW.fbar := ((Category.assoc _ _ _).trans cW.comm).symm
  have w3 : (cW.j ≫ cW.i) ≫ hW = gX ≫ (c.prod c).j ≫ (c.prod c).i := by
    rw [Category.assoc, ← sqi3.w, ← Category.assoc, ← sqj3.w, Category.assoc]
  have w4 : dg f ≫ (c.prod c).j ≫ (c.prod c).i = J ≫ dP c := by
    rw [← Category.assoc, dX_j, Category.assoc, dZ_i, hJ, Category.assoc]
  obtain ⟨rL, hrL⟩ := exists_rE c.j c.i J hJ (unitSh Λ X) hLP
  obtain ⟨rA, hrA⟩ := exists_rE (c.prod c).j (c.prod c).i ((c.prod c).j ≫ (c.prod c).i) rfl (boxT Λ F G) hA
  obtain ⟨rF, hrF⟩ := exists_rE cW.j cW.i (cW.j ≫ cW.i) rfl ((pull (pullback.fst f f) Λ).obj F) hFW
  obtain ⟨rW, hrW⟩ := exists_rE cW.j cW.i (cW.j ≫ cW.i) rfl (boxT Λ F G) hEW
  have k1 := extW_rE_gen _ gZ1 pP c.j c.i cW.j cW.i sqj1 sqi1 J hJ (cW.j ≫ cW.i) rfl w1 F _ hMP hFW ex hex r hr rF hrF
  rw [Category.comp_id] at k1
  have k2 := kappa_rE_gen cW gK (cW.j ≫ cW.i) rfl h2 _ G hFW hEW kap hkap rF hrF rW hrW
  have k3 := extW_rE_gen gX gZ3 hW (c.prod c).j (c.prod c).i cW.j cW.i sqj3 sqi3 ((c.prod c).j ≫ (c.prod c).i) rfl
    (cW.j ≫ cW.i) rfl w3 (boxT Λ F G) _ hA hEW φ₃ hφ₃ rA hrA rW hrW
  have kD := diagD_rE_gen c sqd e J hJ ((c.prod c).j ≫ (c.prod c).i) rfl w4 hA hLP D hD rA hrA rL hrL
  have kl := lam_rE (pullback.fst f f) (pullback.snd f f) pP cW.fbar J (cW.j ≫ cW.i) w1 h2 ex kap rF rW r k1 k2
  exact exists_mu pP cW.fbar hW (dP c) J ((c.prod c).j ≫ (c.prod c).i) (cW.j ≫ cW.i) gX hgX w1 h2 w3 w4 e r rL rA rW φ₃ k3
    _ kl D kD φ hφ incl θ hθ

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Key =====
section

/-!
# S4-EtCup-B, file 25 (step E, geometric 1): the transpose of `ext a ≫ keyIso⁻¹`

* `isIso_extW`;
* **`key_rE`**: `J^*(keyIso) ≫ rE` is the base change `bcF` along `φ₃ = extT (sqK c0 d) E (idE)`;
* **`unit_key`**: `unit ≫ J^*(ext a ≫ keyIso⁻¹) ≫ bcF 1 φ₃ = a`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

variable {Λ : Type} [CommRing Λ]

instance isIso_extW {X' X Z' Z P' P : Scheme.{0}} (gX : X' ⟶ X) (gZ : Z' ⟶ Z) (gP : P' ⟶ P)
    (j : X ⟶ Z) [Etale j] (i : Z ⟶ P) [IsClosedImmersion i] (j' : X' ⟶ Z') [Etale j'] (i' : Z' ⟶ P') [IsClosedImmersion i']
    (sqj : IsPullback gX j' j gZ) (sqi : IsPullback gZ i' i gP) (F : EtSh Λ X) {F' : EtSh Λ X'}
    (v : (pull gX Λ).obj F ⟶ F') [IsIso v] : IsIso (extW gX gZ gP j i j' i' sqj sqi F v) := by
  rw [extW, cmp_eq, cmp_eq]
  infer_instance

/-- Algebra of `unit_key`. -/
theorem unitKey_alg {A B : Type*} [Category A] [Category B] (Jp : A ⥤ B) {E0 E1 R1 : A} (x : E0 ⟶ E1) (k : R1 ≅ E1)
    {N N1 : B} (un : N ⟶ Jp.obj E0) (r0 : Jp.obj E0 ⟶ N) (hun : un ≫ r0 = 𝟙 N) (r1 : Jp.obj E1 ⟶ N1) (a : N ⟶ N1)
    (hr : Jp.map x ≫ r1 = r0 ≫ a) (b : Jp.obj R1 ⟶ N1) (hk : Jp.map k.hom ≫ r1 = b) :
    un ≫ Jp.map (x ≫ k.inv) ≫ b = a := by
  subst hk
  have e : Jp.map (x ≫ k.inv) ≫ Jp.map k.hom = Jp.map x := by
    rw [← Jp.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% e, hr, reassoc_of% hun]

/-- Algebra of `key_rE`. -/
theorem keyRE_alg {B : Type*} [Category B] {X0 X1 X2 X3 N : B} (m : X0 ⟶ X1) (t : X1 ⟶ N) (b : X0 ⟶ X2) (v : X2 ⟶ X3)
    (un : X3 ⟶ N) [Mono un] (h : m ≫ t = b ≫ v ≫ un) (r : X1 ⟶ X3) (hr : r ≫ un = t) : m ≫ r = b ≫ v := by
  rw [← cancel_mono un, Category.assoc, hr, h, Category.assoc]

section Chi

variable {S X0 Y : Scheme.{0}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- **`keyIso` restricted and followed by `rE` is the base change along `φ₃`.** -/
theorem key_rE {K : Type} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x)) (q : ℕ)
    (E : EtSh Λ (pullback f0 g)) :
    (pull (d.j ≫ d.i) Λ).map (keyIso c0 d gZ hP q E).hom ≫
        rE d.j d.i (d.j ≫ d.i) rfl (((c0.baseChange g).Rshriek Λ q).obj E) =
      bcF (push (pullback.snd c0.fbar d.fbar) Λ) (push (c0.baseChange g).fbar Λ) (pull (sqK c0 d).gP Λ)
        (pull (d.j ≫ d.i) Λ) (bcCell Λ (sqK c0 d).gP (d.j ≫ d.i) (pullback.snd c0.fbar d.fbar) (c0.baseChange g).fbar
          (sqK c0 d).hf) q (extT (sqK c0 d) E ((idE Λ (sqK c0 d).gX (sqK_gX c0 d)).hom.app E)) := by
  have := isIso_lshU (Λ := Λ) d.j (((c0.baseChange g).Rshriek Λ q).obj E)
  have h1 := keyRE_alg _ _ _ _ _ (keyIso_chi c0 d gZ hP q E) _
    (rE_unit d.j d.i (d.j ≫ d.i) rfl (((c0.baseChange g).Rshriek Λ q).obj E))
  exact h1.trans (eq_of_heq (bcS_tail (sqK c0 d) q E ((idE Λ (sqK c0 d).gX (sqK_gX c0 d)).hom.app E)))

end Chi

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Kmo =====
section

/-!
# S4-EtCup-B, file 28 (step E, geometric 3): the base change `bcF 1 1` along the key square is an isomorphism

* `isIso_bcF_key`, **`unit_key_inv`**: `unit ≫ J^*(ext a ≫ keyIso⁻¹) ≫ bcF 1 1 = a ≫ R¹(φ₃⁻¹)`;
* `isIso_bcCell_key`: the cell of the key square is an isomorphism at every object;
* `ptNT`: `pullTensMap` as a natural transformation; `tensorRight_preservesEpi`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

section Alg

theorem isoLeft_alg {B : Type*} [Category B] {X0 X1 X2 X3 : B} (m : X0 ⟶ X1) [IsIso m] (r : X1 ⟶ X3) [IsIso r] (b : X0 ⟶ X2)
    (v : X2 ⟶ X3) [IsIso v] (h : m ≫ r = b ≫ v) : IsIso b := by
  have : b = (m ≫ r) ≫ inv v := by rw [h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [this]
  infer_instance

theorem unitInv_alg {B : Type*} [Category B] {X0 X1 X2 X3 : B} (u : X0 ⟶ X1) (b : X1 ⟶ X2) (v : X2 ⟶ X3) (w : X3 ⟶ X2)
    (hw : v ≫ w = 𝟙 X2) (bv : X1 ⟶ X3) (hb : bv = b ≫ v) (a : X0 ⟶ X3) (h : u ≫ bv = a) : u ≫ b = a ≫ w := by
  rw [← h, hb, Category.assoc, Category.assoc, hw, Category.comp_id]

end Alg

variable {Λ : Type} [CommRing Λ]

section Chi

variable {S X0 Y : Scheme.{0}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- `φ₃`. -/
def phi3 (E : EtSh Λ (pullback f0 g)) :
    (pull (sqK c0 d).gP Λ).obj (((c0.prod d).ext Λ).obj E) ⟶ ((c0.baseChange g).ext Λ).obj E :=
  extT (sqK c0 d) E ((idE Λ (sqK c0 d).gX (sqK_gX c0 d)).hom.app E)

theorem phi3_eq (E : EtSh Λ (pullback f0 g)) :
    phi3 c0 d E = extT (sqK c0 d) E ((idE Λ (sqK c0 d).gX (sqK_gX c0 d)).hom.app E) := rfl

instance isIso_phi3 (E : EtSh Λ (pullback f0 g)) : IsIso (phi3 c0 d E) := by
  rw [phi3, extT_extW]
  exact isIso_extW _ _ _ _ _ _ _ _ _ _ _

/-- The base change along the key square. -/
abbrev bcKey (q : ℕ) {A : EtSh Λ (c0.prod d).P} {T : EtSh Λ (c0.baseChange g).P} (φ : (pull (sqK c0 d).gP Λ).obj A ⟶ T) :
    (pull (d.j ≫ d.i) Λ).obj (((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q).obj A) ⟶
      ((push (c0.baseChange g).fbar Λ).rightDerived q).obj T :=
  bcF (push (pullback.snd c0.fbar d.fbar) Λ) (push (c0.baseChange g).fbar Λ) (pull (sqK c0 d).gP Λ)
    (pull (d.j ≫ d.i) Λ) (bcCell Λ (sqK c0 d).gP (d.j ≫ d.i) (pullback.snd c0.fbar d.fbar) (c0.baseChange g).fbar
      (sqK c0 d).hf) q φ

theorem bcKey_phi3 (q : ℕ) (E : EtSh Λ (pullback f0 g)) :
    bcKey c0 d q (phi3 c0 d E) = bcKey c0 d q (𝟙 ((pull (sqK c0 d).gP Λ).obj (((c0.prod d).ext Λ).obj E))) ≫
      ((push (c0.baseChange g).fbar Λ).rightDerived q).map (phi3 c0 d E) := by
  have h := bcF_right (push (pullback.snd c0.fbar d.fbar) Λ) (push (c0.baseChange g).fbar Λ) (pull (sqK c0 d).gP Λ)
    (pull (d.j ≫ d.i) Λ) (bcCell Λ (sqK c0 d).gP (d.j ≫ d.i) (pullback.snd c0.fbar d.fbar) (c0.baseChange g).fbar
      (sqK c0 d).hf) q (𝟙 ((pull (sqK c0 d).gP Λ).obj (((c0.prod d).ext Λ).obj E))) (phi3 c0 d E)
  rwa [Category.id_comp] at h

end Chi

theorem tensorRight_preservesEpi {K : Type} [Field K] {Y : Scheme.{0}} (gY : Y ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType gY] {L : EtSh Λ Y} (hL : FlatClosedStalks L) : (tensorRight L).PreservesEpimorphisms :=
  Functor.preservesEpimorphisms_of_map_exact _ (tensorRight_map_exact gY hL)

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Thu =====
section

/-!
# S4-EtCup-B, file 30a (steps E + F): the inputs of the map `θ` for a class `v = s ≫ dl`

`phiTot`, `hu_geo`, `mono_bcF_cc`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] {X : Scheme.{0}} {f : X ⟶ S} [IsNoetherian X] [LocallyOfFiniteType (f ≫ gS)]
  (c : Cpt f) (hc : C2.IsTower K gS c.fbar) (F G : EtSh Λ X) (hG : FreeClosedStalks Λ G)

/-- `φ_tot = (φ₁ ▷ gW^*G) ≫ kappa ≫ φ₃⁻¹`. -/
def phiTot : (pull (CptSq.ofBC c f).gP Λ).obj ((c.ext Λ).obj F) ⊗ (pull (c.baseChange f).fbar Λ).obj G ⟶
    (pull (sqK c c).gP Λ).obj (((c.prod c).ext Λ).obj (boxT Λ F G)) :=
  (extT (CptSq.ofBC c f) F (𝟙 ((pull (pullback.fst f f) Λ).obj F)) ▷ (pull (c.baseChange f).fbar Λ).obj G) ≫
    (kappaIso (c.baseChange f) ((c.baseChange f).fbar ≫ f ≫ gS) ((pull (pullback.fst f f) Λ).obj F) G).hom ≫
      inv (phi3 c c (boxT Λ F G))

section Diag

end Diag

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Mug =====
section

/-!
# S4-EtCup-B, file 31 (step F, assembly 1): the pairing on the restricted extension, for a compactification

* `sq_ji`, `isPb_dP`, `dg_JJ`, `bc_snd`: the squares of `J = c.j ≫ c.i`, `JJ = cc.j ≫ cc.i`, `jW = cW.j ≫ cW.i`;
* **`exists_mu_geo`**: a map `θ` extending `φ_tot ≫ hW^*(diagD c e)` gives `μ : J^*Y ⊗ G ⟶ Λ` extending `(rE ▷ G) ≫ e`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA

attribute [local instance 2000] etale_cj isProper_ccfbar isClosedImmersion_cci
attribute [local instance 2100] etale_ccj

section Geo

variable {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f)

theorem isIso_prod_i [IsIso c.i] : IsIso (c.prod c).i :=
  inferInstanceAs (IsIso (pullback.map (c.i ≫ c.fbar) (c.i ≫ c.fbar) c.fbar c.fbar c.i c.i (𝟙 _)
    ((Category.comp_id _).trans rfl) ((Category.comp_id _).trans rfl)))

theorem isPb_dP [IsIso c.i] : IsPullback (dZ c) c.i (c.prod c).i (dP c) :=
  haveI := isIso_prod_i c
  IsPullback.of_vert_isIso ⟨dZ_i c⟩

end Geo

/-- Algebra of `phiTot_phi3`. -/
theorem tot_alg {D : Type*} [Category D] {A B C E : D} (a : A ⟶ B) (b : B ⟶ C) (u : E ⟶ C) [IsIso u] :
    (a ≫ b ≫ inv u) ≫ u = a ≫ b := by
  simp

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ]
  {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] {X : Scheme.{0}} {f : X ⟶ S} [LocallyOfFiniteType (f ≫ gS)]
  (c : Cpt f) (F G : EtSh Λ X)

/-- **The pairing on the restricted extension**, for a compactification with `c.i` an isomorphism. -/
theorem exists_mu_geo [IsIso c.i] (e : F ⊗ G ⟶ unitSh Λ X) {Y : EtSh Λ c.P} (incl : (c.ext Λ).obj F ⟶ Y)
    (θ : (pull (CptSq.ofBC c f).gP Λ).obj Y ⊗ (pull (c.baseChange f).fbar Λ).obj G ⟶
      (pull (sqK c c).gP Λ).obj ((push (dP c) Λ).obj ((c.ext Λ).obj (unitSh Λ X))))
    (hθ : ((pull (CptSq.ofBC c f).gP Λ).map incl ▷ (pull (c.baseChange f).fbar Λ).obj G) ≫ θ =
      phiTot K Λ gS c F G ≫ (pull (sqK c c).gP Λ).map (diagD c e)) :
    ∃ μ : (pull (c.j ≫ c.i) Λ).obj Y ⊗ G ⟶ unitSh Λ X,
      ((pull (c.j ≫ c.i) Λ).map incl ▷ G) ≫ μ = (rE c.j c.i (c.j ≫ c.i) rfl F ▷ G) ≫ e := by
  have hφ := tot_alg
    (extT (CptSq.ofBC c f) F (𝟙 ((pull (pullback.fst f f) Λ).obj F)) ▷ (pull (c.baseChange f).fbar Λ).obj G)
    (kappaIso (c.baseChange f) ((c.baseChange f).fbar ≫ f ≫ gS) ((pull (pullback.fst f f) Λ).obj F) G).hom
    (phi3 c c (boxT Λ F G))
  exact exists_mu_gen c (c.baseChange f) ((c.baseChange f).fbar ≫ f ≫ gS) (isPb_dP c) (gX1 := (CptSq.ofBC c f).gX) rfl
    (CptSq.ofBC c f).pbj (CptSq.ofBC c f).pbi (gX := (sqK c c).gX) (sqK_gX c c) (sqK c c).pbj (sqK c c).pbi
    (J := c.j ≫ c.i) rfl e (MP := (c.ext Λ).obj F) (Y := Y) (LP := (c.ext Λ).obj (unitSh Λ X)) rfl rfl
    (E := boxT Λ F G) (F1 := (pull (pullback.fst f f) Λ).obj F) rfl rfl (A := ((c.prod c).ext Λ).obj (boxT Λ F G)) rfl
    (FW := ((c.baseChange f).ext Λ).obj ((pull (pullback.fst f f) Λ).obj F))
    (EW := ((c.baseChange f).ext Λ).obj (boxT Λ F G)) rfl rfl (v1 := 𝟙 ((pull (pullback.fst f f) Λ).obj F)) HEq.rfl
    (extT (CptSq.ofBC c f) F (𝟙 ((pull (pullback.fst f f) Λ).obj F))) (heq_of_eq (extT_extW _ _ _))
    (kappaIso (c.baseChange f) ((c.baseChange f).fbar ≫ f ≫ gS) ((pull (pullback.fst f f) Λ).obj F) G).hom HEq.rfl
    (v3 := (idE Λ (sqK c c).gX (sqK_gX c c)).hom.app (boxT Λ F G)) rfl (phi3 c c (boxT Λ F G))
    (heq_of_eq ((phi3_eq c c (boxT Λ F G)).trans (extT_extW _ _ _))) (diagD c e) HEq.rfl
    (rE c.j c.i (c.j ≫ c.i) rfl F) HEq.rfl (phiTot K Λ gS c F G) hφ incl θ hθ

end RamanujanPetersson.EtCupB

end

end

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

end Gen

section GenB

end GenB

section A1

variable (k : Type) [Field k] [IsAlgClosed k] (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (Λ : Type) [CommRing Λ] [Finite Λ]

omit [IsAlgClosed k] in
theorem hSA1 (y : P1 k) : y ∈ ({P1.infPt k} : Finset (P1 k)) ↔ y ∉ Set.range (chartA1 k) := by
  rw [Finset.mem_singleton]
  constructor
  · rintro rfl
    exact EtPi1Geo.infPt_notMem (k := k)
  · intro h
    by_contra hne
    exact h ((P1.mem_range_chartA1_iff k y).2 hne)

end A1

end RamanujanPetersson.EtArithC1

end


end

-- ===== S4.Def_RP_EtCupB_Win =====
section

/-!
# S4-EtCup-B, file 33 (step G): `W∞` gives `j_! M ≅ j_* M`

* `stalk_push_isZero_of_wildBase`: the stalk of `jI_* G'` at `t` is zero under `WildBase t jI G'`;
* `isIso_pullAdj_counit_etale`: the counit `J^*J_* ⟶ 𝟙` of an open immersion is an isomorphism;
* **`isIso_unit_ext_A1`**: for `M` lisse on `A¹` with `WInf`, `unit : ext M ⟶ J_*J^*(ext M)` is an isomorphism.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.EtMV

theorem stalk_push_isZero_of_wildBase (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A)))) {Λ : Type} [CommRing Λ]
    {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j] [Nonempty U] (G : EtSh Λ U) (hG : IsLisse Λ G)
    (hW : EtH2W.WildBase t j G) : IsZero (stalk Λ ((push j Λ).obj G) t) := by
  obtain ⟨Pw, h1, -, -, h4⟩ := hW (GenPt.PP A t) inferInstance
    ((GenPt.PP_ker A t).symm.trans (Ideal.ext fun a => by
      rw [RingHom.mem_ker, EtPi1Geo.chi_eq_zero_iff]))
  have h5 : ∀ x : stalk Λ ((push j Λ).obj G) t, x = 0 := fun x => by
    apply (RelFull.spInv_bijective k A t ht j G hG).1
    rw [map_zero]
    apply Subtype.ext
    exact h4 _ fun π hπ => (RelFull.spInv k A t ht _ x).2 π (h1 π hπ)
  have : Subsingleton (stalk Λ ((push j Λ).obj G) t) := ⟨fun a b => (h5 a).trans (h5 b).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- The counit of `J^* ⊣ J_*` is an isomorphism for an open immersion. -/
theorem isIso_pullAdj_counit_open {Λ : Type} [CommRing Λ] {X P : Scheme.{0}} (J : X ⟶ P) [IsOpenImmersion J] :
    IsIso (pullAdj J Λ).counit := by
  have h : IsIso (lshPullAdj J Λ).unit := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun G => isIso_lshU J G
  exact (CategoryTheory.Adjunction.Triple.mk (lshPullAdj J Λ) (pullAdj J Λ)).isIso_unit_iff_isIso_counit.1 h

theorem isIso_map_unit {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [IsIso adj.counit] (E : C) :
    IsIso (L.map (adj.unit.app E)) := by
  have h := adj.left_triangle_components E
  rw [← IsIso.eq_comp_inv, Category.id_comp] at h
  rw [h]
  infer_instance

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- The stalk of `(chartA1)_* M` at `∞` is zero. -/
theorem stalk_push_chartA1_isZero (M : EtSh Λ (A1 k)) (hM : IsLisse Λ M) (hW : EtH2W.WInf k M) :
    IsZero (stalk Λ ((push (chartA1 k) Λ).obj M) (P1.infPt k)) := by
  have h1 := stalk_push_isZero_of_wildBase k k[X] (EtH2W.tInf k) (EtH2W.isClosed_tInf k) (EtH2W.jInf k)
    ((res (EtH2W.sInf k) Λ).obj M) (PushBC.isLisse_res (EtH2W.sInf k) hM) hW
  have h2 := h1.of_iso (PushBC.stkBC (PushBC.p1Chart k (P1.infPt k)) (chartA1 k) Λ M (EtH2W.tInf k))
  rwa [PushBC.p1Chart_p1Pt] at h2

/-- The stalk of `ext M` off the image is zero. -/
theorem stalk_ext_A1_isZero (M : EtSh Λ (A1 k)) (p : P1 k) (hp : p ∉ Set.range (chartA1 k)) :
    IsZero (((geomPtAt p).stalkF Λ).obj ((push (A1.cpt k).i Λ).obj ((lsh (A1.cpt k).j Λ).obj M))) := by
  have h : IsZero (((geomPtAt p).stalkF Λ).obj ((lsh (chartA1 k) Λ).obj M)) := lsh_stalk_isZero (chartA1 k) Λ (geomPtAt p) (by
    rw [center_geomPtAt]
    exact hp) M
  exact h.of_iso (((geomPtAt p).stalkF Λ).mapIso ((pushId Λ (P1 k)).app ((lsh (chartA1 k) Λ).obj M)))

theorem cpt_ji : (A1.cpt k).j ≫ (A1.cpt k).i = chartA1 k := Category.comp_id _

/-- The stalk of `J_*J^*(ext M)` at `∞` is zero. -/
theorem stalk_push_pull_A1_isZero (M : EtSh Λ (A1 k)) (hM : IsLisse Λ M) (hW : EtH2W.WInf k M) :
    IsZero (((geomPtAt (X := (A1.cpt k).P) (P1.infPt k)).stalkF Λ).obj ((push ((A1.cpt k).j ≫ (A1.cpt k).i) Λ).obj
      ((pull ((A1.cpt k).j ≫ (A1.cpt k).i) Λ).obj (((A1.cpt k).ext Λ).obj M)))) := by
  have : IsIso (A1.cpt k).i := inferInstanceAs (IsIso (𝟙 (P1 k)))
  have e1 := isIso_rE (Λ := Λ) (A1.cpt k).j (A1.cpt k).i ((A1.cpt k).j ≫ (A1.cpt k).i) rfl M
  have h : ∀ J : A1 k ⟶ P1 k, J = chartA1 k → IsZero (stalk Λ ((push J Λ).obj M) (P1.infPt k)) := by
    rintro _ rfl
    exact stalk_push_chartA1_isZero k M hM hW
  exact (h _ (cpt_ji k)).of_iso (((geomPtAt (X := (A1.cpt k).P) (P1.infPt k)).stalkF Λ).mapIso
    ((push ((A1.cpt k).j ≫ (A1.cpt k).i) Λ).mapIso
      (asIso (rE (A1.cpt k).j (A1.cpt k).i ((A1.cpt k).j ≫ (A1.cpt k).i) rfl M))))

theorem eq_infPt (p : (A1.cpt k).P) (hp : p ∉ Set.range ((A1.cpt k).j ≫ (A1.cpt k).i)) :
    p ∉ Set.range (chartA1 k) ∧ p = P1.infPt k := by
  have h : ∀ J : A1 k ⟶ P1 k, J = chartA1 k → p ∉ Set.range J → p ∉ Set.range (chartA1 k) := by
    rintro _ rfl hp
    exact hp
  have h1 := h _ (cpt_ji k) hp
  exact ⟨h1, Finset.mem_singleton.1 ((EtArithC1.hSA1 k p).2 h1)⟩

/-- **`j_! M ≅ J_* J^* j_! M`** for `M` lisse on `A¹` with `W∞`. -/
theorem isIso_unit_ext_A1 (M : EtSh Λ (A1 k)) (hM : IsLisse Λ M) (hW : EtH2W.WInf k M) :
    IsIso ((pullAdj ((A1.cpt k).j ≫ (A1.cpt k).i) Λ).unit.app (((A1.cpt k).ext Λ).obj M)) := by
  have hi : IsIso (A1.cpt k).i := inferInstanceAs (IsIso (𝟙 (P1 k)))
  have hop : IsOpenImmersion ((A1.cpt k).j ≫ (A1.cpt k).i) := inferInstance
  have := isIso_pullAdj_counit_open (Λ := Λ) ((A1.cpt k).j ≫ (A1.cpt k).i)
  have := isIso_map_unit (pullAdj ((A1.cpt k).j ≫ (A1.cpt k).i) Λ) (((A1.cpt k).ext Λ).obj M)
  have hft : LocallyOfFiniteType (A1.cpt k).fbar := inferInstance
  have hft2 : LocallyOfFiniteType (((A1.cpt k).j ≫ (A1.cpt k).i) ≫ (A1.cpt k).fbar) := inferInstance
  refine isIso_of_pull_zero Λ (A1.cpt k).fbar ((A1.cpt k).j ≫ (A1.cpt k).i)
    ((A1.cpt k).j ≫ (A1.cpt k).i).isOpenEmbedding.injective _ ?_ ?_
  · intro p _ hp
    exact stalk_ext_A1_isZero k M p (eq_infPt k p hp).1
  · intro p _ hp
    obtain rfl := (eq_infPt k p hp).2
    exact stalk_push_pull_A1_isZero k M hM hW

end RamanujanPetersson.EtCupB

end

end


