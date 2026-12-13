-- Prove2me | Definitions.hex_fd.hex_01.Def_RPLib_FX_EtCupA_064
-- name    : RPLib_FX_EtCupA_064
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T10:06:05.112234+00:00
-- url     : https://prove2.me/theorems/fd018658-b2a7-5770-94bc-dfe483be8963
-- title:
--   The relative cup pairing of an open curve over a base, library file 064
-- statement:
--   File 064 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_Ge`: S4-EtCup-A, STALK: the consumer form
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_3d.hex_a2.Def_RPLib_FX_EtCupA_033
import Definitions.hex_0c.hex_b9.Def_RPLib_FX_EtCupA_063

/-!
# The relative cup pairing of an open curve over a base, library file 064

Declarations of the formalization of the cup product pairing
R^1 f_! F tensor R^1 f_! (F^dual) -> Lambda(-1) for f : U -> S, U open in A^1 x S (cupRel: Kuenneth
isomorphism, restriction to the diagonal, evaluation, trace), of its adjoint map (a4map), of the absolute
pairing on the affine line (cupAbs) and of the compatibility of all the pieces with base change to a
rational point of S (cupRel_stalk_lisse),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth and Frobenius structure libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_Lisse2D_*, RPLib_FX_AuxSheaf_*, RPLib_FX_Degen_* and
RPLib_FX_FourB_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCupA_Ge`: S4-EtCup-A, STALK: the consumer form
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_Ge =====
section

/-!
# S4-EtCup-A, STALK: the consumer form

For `F` lisse with finite projective values on `U ⊆ A^1 × S`, a section `σ : Spec K ⟶ S` of `gS` and the fibre
`k : A^1_K ⟶ U` over `σ`, with `q = stSq .. : CptSq (A1.cpt K) (cU K gS ι) σ` (its `gX` is `k`):
* `q.isoS : σ^* R^n f_! F ≅ H^n_c(A^1_K, k^*F)` and `q.dualIsoS : σ^* R^n f_!(F^∨) ≅ H^n_c(A^1_K, (k^*F)^∨)`
  (invertibility: `isIso_bcS_stSq`, `isIso_dualCmp`);
* **`cupRel_stalk_lisse`**: through these isomorphisms `σ^*(cupRel F)` is the absolute cup pairing `cupAbs (k^*F)`.

`isoS`, `dualIsoS` are stated for a general `CptSq`: a `def` at `stSq` would abstract the `HasPullback` proof inside
`cU K gS ι` into a `_proof_1` constant, and the kernel then unfolds the compositions of schemes (10 s per comparison).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPD2A
  RamanujanPetersson.EtArithA

namespace CptSq

end CptSq

attribute [local instance 2000] Etale.instOfIsOpenImmersion

variable (K : Type) [Field K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) {U : Scheme.{0}}
  (ι : U ⟶ pullback (A1.toSpecK K) gS) [IsOpenImmersion ι] (σ : Spec (CommRingCat.of K) ⟶ S) (hσ : σ ≫ gS = 𝟙 _)
  (k : A1 K ⟶ U) (hk : secL gS σ hσ (A1.toSpecK K) = k ≫ ι)
variable [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) [IsNoetherian S] [LocallyOfFiniteType gS] [IsNoetherian U]
  [LocallyOfFiniteType ((ι ≫ pullback.snd (A1.toSpecK K) gS) ≫ gS)]

/-- **STALK (consumer form)**: for `F` lisse, the relative cup pairing at a rational point `σ` is, through the
isomorphisms `isoS`, `dualIsoS` of `stSq`, the absolute cup pairing `H^1_c(A^1_K, M) ⊗ H^1_c(A^1_K, M^∨) ⟶ Λ(-1)` of the
fibre `M = k^*F`. -/
theorem cupRel_stalk_lisse (F : EtSh Λ U) (hL : IsLisseProj Λ F)
    (hF : ∀ q : ℕ, q ≠ 1 → IsZero (((cU K gS ι).Rshriek Λ q).obj F))
    (hM : FreeClosedStalks Λ (((cU K gS ι).Rshriek Λ 1).obj F)) (hD : FreeClosedStalks Λ (dualSh F)) :
    (pullTensMap Λ σ (((cU K gS ι).Rshriek Λ 1).obj F) (((cU K gS ι).Rshriek Λ 1).obj (dualSh F)) ≫
        (((stSq K gS ι σ hσ k hk).isoS 1 F (isIso_bcS_stSq K gS ι σ hσ k hk Λ p l hl m hΛ 1 F)).hom ⊗ₘ
          ((stSq K gS ι σ hσ k hk).dualIsoS 1 F (isIso_bcS_stSq K gS ι σ hσ k hk Λ p l hl m hΛ 1 (dualSh F))
            (isIso_dualCmp k hL)).hom)) ≫
        cupAbs K Λ p l hl m hΛ ((pull k Λ).obj F)
          (fun q hq => isZero_stSq K gS ι σ hσ k hk Λ p l hl m hΛ q F (hF q hq))
          (free_stSq K gS ι σ hσ k hk Λ p l hl m hΛ 1 F hM)
          (free_dual_fibre K gS ι σ hσ k hk Λ F hL hD) =
      (pull σ Λ).map (cupRel K Λ p l hl m hΛ gS ι F hF hM hD) ≫ (twPull K Λ (l ^ m) σ (-1)).hom := by
  rw [CptSq.isoS_hom, CptSq.dualIsoS_hom]
  exact cupRel_stalk K gS ι σ hσ k hk Λ p l hl m hΛ F hF hM hD _ _ _

end RamanujanPetersson.EtCupA

end

end


