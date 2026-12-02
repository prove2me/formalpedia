-- Prove2me | Definitions.hex_02.hex_c1.Def_HodgeComputerFormal_CechDeRham_PurityCechAPI
-- name    : HodgeComputerFormal_CechDeRham_PurityCechAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:12:03.275641+00:00
-- url     : https://prove2.me/theorems/02c1208a-cf17-50c6-8df8-447d6bf5c600
-- title:
--   HodgeComputer definitions: CechDeRham PurityCechAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_PurityCechAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/PurityCech.lean

import Definitions.hex_86.hex_5a.Def_HodgeComputerFormal_CechDeRham_PurityCech_Core
import Theorems.hex_ad.hex_06.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechDeRham_purityCech_acyclic

set_option autoImplicit false

noncomputable section

namespace HodgeComputer.CechDeRham

universe u v

theorem algCechDeRhamBicomplex_tot_H_subsingleton
    {K : Type u} [Field K] [CharZero K]
    {A : Type u} [CommRing A] [Algebra K A]
    {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K A (t i))
    (n : ℕ) (hn : n < 2 * c) :
    Subsingleton ((algCechDeRhamBicomplex K A t).tot.H (Int.ofNat n)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_purityCech_acyclic hreg b hb n hn

end HodgeComputer.CechDeRham


