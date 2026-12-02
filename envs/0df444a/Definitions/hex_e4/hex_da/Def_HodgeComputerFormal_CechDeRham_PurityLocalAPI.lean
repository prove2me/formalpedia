-- Prove2me | Definitions.hex_e4.hex_da.Def_HodgeComputerFormal_CechDeRham_PurityLocalAPI
-- name    : HodgeComputerFormal_CechDeRham_PurityLocalAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:32:16.19958+00:00
-- url     : https://prove2.me/theorems/e4daacb1-3adc-55a8-b580-807035385729
-- title:
--   HodgeComputer definitions: CechDeRham PurityLocalAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_PurityLocalAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/PurityLocal.lean

import Definitions.hex_30.hex_2a.Def_HodgeComputerFormal_CechDeRham_PurityLocal_Core
import Theorems.hex_dd.hex_02.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechDeRham_purityLocal

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u v

theorem H_dR_support_vanish_of_permRegular_open
    {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {W V : X.Opens} (hV : IsAffineOpen V)
    {c : ℕ} (t : Fin c → Sec sX V) (hreg : IsPermRegular (Sec sX V) t)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) (Sec sX V) (KaehlerDifferential K (Sec sX V)))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K (Sec sX V) (t i))
    (hWV : W ⊓ V = ⨆ i : Fin c, X.basicOpen (secToΓ sX V (t i)))
    {O : X.Opens} (hOaff : IsAffineOpen O) (hOV : O ≤ V)
    (hO : Nonempty (FinAffineCover O.toScheme))
    (hWO : Nonempty (FinAffineCover (W ⊓ O).toScheme))
    (n : ℤ) (hn : n < 2 * (c : ℤ)) :
    Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O ≤ O))
      (sX := O.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO hWO n) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_purityLocal.{u, v}).H_dR_support_vanish_of_permRegular_open sX hV t hreg b hb hWV hOaff hOV hO hWO n hn

theorem H_dR_support_vanish_of_permRegular_cover
    {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens} {m c : ℕ} (V : Fin m → X.Opens)
    (hVaff : ∀ i, IsAffineOpen (V i)) (hcov : W ⊔ ⨆ i, V i = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (hchart : ∀ i : Fin m, ∃ (t : Fin c → Sec sX (V i)),
      IsPermRegular (Sec sX (V i)) t ∧
      (W ⊓ V i = ⨆ j : Fin c, X.basicOpen (secToΓ sX (V i) (t j))) ∧
      ∃ (r : ℕ) (b : Module.Basis (Fin c ⊕ Fin r) (Sec sX (V i)) (KaehlerDifferential K (Sec sX (V i)))),
        ∀ j : Fin c, b (Sum.inl j) = KaehlerDifferential.D K (Sec sX (V i)) (t j))
    (n : ℤ) (hn : n < 2 * (c : ℤ)) :
    Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_purityLocal.{u, 0}).H_dR_support_vanish_of_permRegular_cover sX V hVaff hcov hX hW hchart n hn

end HodgeComputer.CechDeRham


