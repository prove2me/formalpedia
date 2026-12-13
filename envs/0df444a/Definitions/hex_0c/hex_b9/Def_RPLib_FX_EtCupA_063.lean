-- Prove2me | Definitions.hex_0c.hex_b9.Def_RPLib_FX_EtCupA_063
-- name    : RPLib_FX_EtCupA_063
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T09:53:58.607433+00:00
-- url     : https://prove2.me/theorems/0cb9995d-b45f-587b-84a1-e97cd1e87e88
-- title:
--   The relative cup pairing of an open curve over a base, library file 063
-- statement:
--   File 063 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_K6c`: S4-EtCup-A, STALK (K6): **the cup pairing commutes with base change**
--   * `S4.Def_RP_EtCupA_Fc`: S4-EtCup-A, STALK: **the relative cup pairing at a rational point is the absolute cup pairing**
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_81.hex_5f.Def_RPLib_FX_EtCupA_026
import Definitions.hex_d9.hex_0f.Def_RPLib_FX_EtCupA_045
import Definitions.hex_75.hex_9d.Def_RPLib_FX_EtCupA_058
import Definitions.hex_8a.hex_36.Def_RPLib_FX_EtCupA_062

/-!
# The relative cup pairing of an open curve over a base, library file 063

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

* `S4.Def_RP_EtCupA_K6c`: S4-EtCup-A, STALK (K6): **the cup pairing commutes with base change**
* `S4.Def_RP_EtCupA_Fc`: S4-EtCup-A, STALK: **the relative cup pairing at a rational point is the absolute cup pairing**
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_K6c =====
section

/-!
# S4-EtCup-A, STALK (K6): **the cup pairing commutes with base change**

* `diagBox_bc`: the restriction to the diagonal of an external product under base change;
* **`cupGen_bc`**: `cupGen` commutes with base change along a cartesian morphism of compactifications.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC.EtMV

section Diag

end Diag

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S S' : Scheme.{0}} [IsNoetherian S] [IsNoetherian S']
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]
  (gS' : S' ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS']
  {X : Scheme.{0}} {f : X ⟶ S} [IsNoetherian X] [LocallyOfFiniteType (f ≫ gS)]
  {X' : Scheme.{0}} {f' : X' ⟶ S'} [IsNoetherian X'] [LocallyOfFiniteType (f' ≫ gS')]
  {c : Cpt f} {c' : Cpt f'} {g : S' ⟶ S} (q : CptSq c' c g)

/-- **The cup pairing commutes with base change**: for `θ : g^*T ⟶ T'` compatible with the traces, the pairing
of `gX^*F`, `gX^*G` attached to the pulled back `e`, composed with the base change maps of `R^1`, is `g^*` of the
pairing of `F`, `G`. -/
theorem cupGen_bc (hc : C2.IsTower K gS c.fbar) (hc' : C2.IsTower K gS' c'.fbar) {T : EtSh Λ S} {T' : EtSh Λ S'}
    (tr : (c.Rshriek Λ 2).obj (unitSh Λ X) ⟶ T) (tr' : (c'.Rshriek Λ 2).obj (unitSh Λ X') ⟶ T')
    (θ : (pull g Λ).obj T ⟶ T')
    (htr : (pull g Λ).map tr ≫ θ =
      (q.bcS Λ 2).app (unitSh Λ X) ≫ (c'.Rshriek Λ 2).map (pullUnit Λ q.gX).inv ≫ tr')
    (F G : EtSh Λ X) (H : KunHyp Λ c F G) (H' : KunHyp Λ c' ((pull q.gX Λ).obj F) ((pull q.gX Λ).obj G))
    (hg : FreeClosedStalks Λ ((pull g Λ).obj ((c.Rshriek Λ 1).obj F))) (e : F ⊗ G ⟶ unitSh Λ X) :
    (pullTensMap Λ g ((c.Rshriek Λ 1).obj F) ((c.Rshriek Λ 1).obj G) ≫
        ((q.bcS Λ 1).app F ⊗ₘ (q.bcS Λ 1).app G)) ≫
        cupGen K Λ p l hl m hΛ gS' c' hc' tr' ((pull q.gX Λ).obj F) ((pull q.gX Λ).obj G) H'.van H'.free H'.freeR
          (pullPair Λ q.gX e) =
      (pull g Λ).map (cupGen K Λ p l hl m hΛ gS c hc tr F G H.van H.free H.freeR e) ≫ θ :=
  cup_alg (pull g Λ) (pull q.gX Λ) (c.Rshriek Λ 2) (c'.Rshriek Λ 2) (q.bcS Λ 2)
    (kunnethIso Λ K p l hl m hΛ gS c hc c hc F G 1 H.van H.free H.freeR 1)
    (kunnethIso Λ K p l hl m hΛ gS' c' hc' c' hc' ((pull q.gX Λ).obj F) ((pull q.gX Λ).obj G) 1 H'.van H'.free
      H'.freeR 1) _ _
    (kunnethIso_bc Λ K p l hl m hΛ gS gS' q q hc hc' hc hc' F G H H' hg) _ _ _ (diagBox_bc q 2 F G) _ _
    (pullUnit Λ q.gX).inv
    ((pairPull_e Λ q.gX (q.prod q).gX (hdg q) (prodGX_fst q q) (prodGX_snd q q) e).trans
      (Category.assoc _ _ _).symm) tr tr' θ htr

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Fc =====
section

/-!
# S4-EtCup-A, STALK: **the relative cup pairing at a rational point is the absolute cup pairing**

* `cupG_bc`: the cup pairing `R^1 f_! F ⊗ R^1 f_! F^∨ ⟶ T` commutes with base change (through `dualCmp`);
* `isPb_stSq`, `isIso_bcS_stSq`: the base change maps of the fibre square `stSq` are isomorphisms;
* **`cupRel_stalk`**: `σ^*(cupRel F)` is `cupAbs (k^*F)`.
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

section Gen

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S S' : Scheme.{0}} [IsNoetherian S] [IsNoetherian S']
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]
  (gS' : S' ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS']
  {X : Scheme.{0}} {f : X ⟶ S} [IsNoetherian X] [LocallyOfFiniteType (f ≫ gS)]
  {X' : Scheme.{0}} {f' : X' ⟶ S'} [IsNoetherian X'] [LocallyOfFiniteType (f' ≫ gS')]
  {c : Cpt f} {c' : Cpt f'} {g : S' ⟶ S} (q : CptSq c' c g)

/-- **The cup pairing `R^1 f_! F ⊗ R^1 f_! F^∨ ⟶ T` commutes with base change.** -/
theorem cupG_bc (hc : C2.IsTower K gS c.fbar) (hc' : C2.IsTower K gS' c'.fbar) {T : EtSh Λ S} {T' : EtSh Λ S'}
    (tr : (c.Rshriek Λ 2).obj (unitSh Λ X) ⟶ T) (tr' : (c'.Rshriek Λ 2).obj (unitSh Λ X') ⟶ T')
    (θ : (pull g Λ).obj T ⟶ T')
    (htr : (pull g Λ).map tr ≫ θ =
      (q.bcS Λ 2).app (unitSh Λ X) ≫ (c'.Rshriek Λ 2).map (pullUnit Λ q.gX).inv ≫ tr')
    (F : EtSh Λ X) (H : KunHyp Λ c F (dualSh F)) (H' : KunHyp Λ c' ((pull q.gX Λ).obj F) ((pull q.gX Λ).obj (dualSh F)))
    (H'' : KunHyp Λ c' ((pull q.gX Λ).obj F) (dualSh ((pull q.gX Λ).obj F)))
    (hg : FreeClosedStalks Λ ((pull g Λ).obj ((c.Rshriek Λ 1).obj F))) :
    (pullTensMap Λ g ((c.Rshriek Λ 1).obj F) ((c.Rshriek Λ 1).obj (dualSh F)) ≫
        ((q.bcS Λ 1).app F ⊗ₘ ((q.bcS Λ 1).app (dualSh F) ≫ (c'.Rshriek Λ 1).map (dualCmp Λ q.gX F)))) ≫
        cupG K Λ p l hl m hΛ gS' c' hc' tr' ((pull q.gX Λ).obj F) H''.van H''.free H''.freeR =
      (pull g Λ).map (cupG K Λ p l hl m hΛ gS c hc tr F H.van H.free H.freeR) ≫ θ := by
  rw [cupG_eq_cupGen, cupG_eq_cupGen]
  exact stalk_alg _ _ _ _ _ _ _ (cupGen_natR Λ K p l hl m hΛ gS' c' hc' tr' _ (dualCmp Λ q.gX F) H' H'' _)
    (congrArg (cupGen K Λ p l hl m hΛ gS' c' hc' tr' _ _ H'.van H'.free H'.freeR) (dualCmp_ev q.gX F)) _
    (cupGen_bc K Λ p l hl m hΛ gS gS' q hc hc' tr tr' θ htr F (dualSh F) H H' hg (evU F))

end Gen

section Fib

attribute [local instance 2000] Etale.instOfIsOpenImmersion

variable (K : Type) [Field K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) {U : Scheme.{0}}
  (ι : U ⟶ pullback (A1.toSpecK K) gS) [IsOpenImmersion ι] (σ : Spec (CommRingCat.of K) ⟶ S) (hσ : σ ≫ gS = 𝟙 _)
  (k : A1 K ⟶ U) (hk : secL gS σ hσ (A1.toSpecK K) = k ≫ ι)

variable [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) [IsNoetherian S] [LocallyOfFiniteType gS] [IsNoetherian U]
  [LocallyOfFiniteType ((ι ≫ pullback.snd (A1.toSpecK K) gS) ≫ gS)]

/-- **STALK: the relative cup pairing at a rational point `σ` is the absolute cup pairing of the fibre `k^*F`**,
through the base change isomorphisms `σ^* R^1 f_! ≅ R^1_c(A^1_K, k^* -)` and `dualCmp : k^*(F^∨) ⟶ (k^*F)^∨`. -/
theorem cupRel_stalk (F : EtSh Λ U) (hF : ∀ q : ℕ, q ≠ 1 → IsZero (((cU K gS ι).Rshriek Λ q).obj F))
    (hM : FreeClosedStalks Λ (((cU K gS ι).Rshriek Λ 1).obj F)) (hD : FreeClosedStalks Λ (dualSh F))
    (hF' : ∀ q : ℕ, q ≠ 1 → IsZero (((A1.cpt K).Rshriek Λ q).obj ((pull k Λ).obj F)))
    (hM' : FreeClosedStalks Λ (((A1.cpt K).Rshriek Λ 1).obj ((pull k Λ).obj F)))
    (hD' : FreeClosedStalks Λ (dualSh ((pull k Λ).obj F))) :
    (pullTensMap Λ σ (((cU K gS ι).Rshriek Λ 1).obj F) (((cU K gS ι).Rshriek Λ 1).obj (dualSh F)) ≫
        (((stSq K gS ι σ hσ k hk).bcS Λ 1).app F ⊗ₘ
          (((stSq K gS ι σ hσ k hk).bcS Λ 1).app (dualSh F) ≫
            ((A1.cpt K).Rshriek Λ 1).map (dualCmp Λ k F)))) ≫
        cupAbs K Λ p l hl m hΛ ((pull k Λ).obj F) hF' hM' hD' =
      (pull σ Λ).map (cupRel K Λ p l hl m hΛ gS ι F hF hM hD) ≫ (twPull K Λ (l ^ m) σ (-1)).hom := by
  have h1 : LocallyOfFiniteType (σ ≫ gS) := by rw [hσ]; infer_instance
  have h2 : LocallyOfFiniteType (k ≫ (ι ≫ pullback.snd (A1.toSpecK K) gS) ≫ gS) := by
    rw [k_comp K gS ι σ hσ k hk]; infer_instance
  exact cupG_bc K Λ p l hl m hΛ gS (𝟙 _) (stSq K gS ι σ hσ k hk) (hcU K gS ι) (C2.isTower_A1 K)
    (trTw K Λ p l hl m hΛ gS ι) (trA K Λ p l hl m hΛ) (twPull K Λ (l ^ m) σ (-1)).hom
    (trTw_stalk K gS ι σ hσ k hk Λ p l hl m hΛ) F ⟨hF, hM, hD⟩
    ⟨hF', hM', freeClosedStalks_pull ((ι ≫ pullback.snd (A1.toSpecK K) gS) ≫ gS) k hD⟩ ⟨hF', hM', hD'⟩
    (freeClosedStalks_pull gS σ hM)

end Fib

end RamanujanPetersson.EtCupA

end

end


