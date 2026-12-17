-- Prove2me | Definitions.hex_3a.hex_d6.Def_RPLib_FX_MoB_025
-- name    : RPLib_FX_MoB_025
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:24:54.787545+00:00
-- url     : https://prove2.me/theorems/3ad6bf28-7361-566a-8d84-1630d9b5cf4f
-- title:
--   Katz's fourth-moment reduction, library file 025
-- statement:
--   File 025 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupB_Cns`: S4-EtCup-B, file 50: the duality of the consumers' families (S4-MomentA)
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_0b.hex_6d.Def_RPLib_FX_MoB_005
import Definitions.hex_a1.hex_20.Def_RPLib_FX_MoB_012
import Definitions.hex_86.hex_76.Def_RPLib_FX_MoB_020

/-!
# Katz's fourth-moment bound, library file 025

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCupB_Cns`: S4-EtCup-B, file 50: the duality of the consumers' families (S4-MomentA)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupB_Cns =====
section

/-!
# S4-EtCup-B, file 50: the duality of the consumers' families (S4-MomentA)

* **`famDual`**: `R¹ pr_!(L_ψ(-f) ⊗ pr^*M^∨) ≅ Hom(R¹ pr_!(L_ψ(f) ⊗ pr^*M), Λ(-1))` on `S`, for `W∞` fibres;
* **`auxDual`**: the case of Katz's auxiliary sheaves `G = R¹ pr_!(pr^*F ⊗ L_ψ(T^N + aT + bT^e))` on `A²`;
* `auxDualU`: `Ḡ ≅ G^∨` (the geometric form, `Λ(-1)` trivialised).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C3
  RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtCompact RamanujanPetersson.EtCupA RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.AuxSheaf RamanujanPetersson.Lisse2D
  RamanujanPetersson.EtFinite Polynomial

variable (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] [Field K]
  [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] [ExpChar K p] [PerfectRing K p]
  (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ] [Module.Injective Λ Λ] (ψ : AddChar Fq Λ)
  (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (hlp : l ≠ p) (m : ℕ) (hm : 0 < m)

/-- **The duality of Katz's auxiliary sheaves** (S4-MomentA): `Ḡ ≅ Hom(G, Λ(-1))` on `A²` for
`G = R¹ pr_!(pr^*F ⊗ L_ψ(T^N + aT + bT^e))`. -/
def auxDual (hΛ' : ((l ^ m : ℕ) : Λ) = 0) (F : EtSh Λ (A1 K)) (hF : IsLisseProj Λ F)
    (hFr : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj F)))
    (N e r : ℕ) (hN : 1 < N) (he : e < N) (hpN : ¬ ringChar Fq ∣ N) (hψ : ∃ a, IsUnit (ψ a - 1))
    (hFb : EtH2W.UpperTriv K F (N : ℚ)) (hK : K4C Fq K Λ ψ F N e r)
    (hRG : FreeClosedStalks Λ (auxRbar Fq K Λ ψ F N e)) :
    auxRbar Fq K Λ ψ F N e ≅ homSh (auxR Fq K Λ ψ F N e 1) (tw K Λ (l ^ m) (AnP K 2) (-1)) :=
  famDual p Fq K Λ ψ l hl hlp m hm (smul_eq_zero_of_cast hΛ') (AnP.toSpecK K 2) (g2Fn K N e) hF
    (fibWInf_g2 Fq K Λ ψ l hl m hΛ' F N e hN he hpN hψ hFb) (freeClosed_auxR p Fq K Λ ψ l hl m hΛ' F N e r hK) hRG
    (auxR_isLisse Fq K Λ ψ p l hl m hΛ' F hF.isLisse hFr N e r hK)

/-- **`Ḡ ≅ G^∨`**, the geometric form of `auxDual` (`Λ(-1)` trivialised by `twTrivL`). -/
def auxDualU (hΛ' : ((l ^ m : ℕ) : Λ) = 0) (F : EtSh Λ (A1 K)) (hF : IsLisseProj Λ F)
    (hFr : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj F)))
    (N e r : ℕ) (hN : 1 < N) (he : e < N) (hpN : ¬ ringChar Fq ∣ N) (hψ : ∃ a, IsUnit (ψ a - 1))
    (hFb : EtH2W.UpperTriv K F (N : ℚ)) (hK : K4C Fq K Λ ψ F N e r)
    (hRG : FreeClosedStalks Λ (auxRbar Fq K Λ ψ F N e)) :
    auxRbar Fq K Λ ψ F N e ≅ dualSh (auxR Fq K Λ ψ F N e 1) :=
  auxDual p Fq K Λ ψ l hl hlp m hm hΛ' F hF hFr N e r hN he hpN hψ hFb hK hRG ≪≫
    homTwIso K Λ l hl m (smul_eq_zero_of_cast hΛ') (auxR Fq K Λ ψ F N e 1)

end RamanujanPetersson.EtCupB

end

end


