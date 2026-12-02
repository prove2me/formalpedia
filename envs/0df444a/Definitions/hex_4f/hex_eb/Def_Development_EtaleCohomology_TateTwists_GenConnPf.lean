-- Prove2me | Definitions.hex_4f.hex_eb.Def_Development_EtaleCohomology_TateTwists_GenConnPf
-- name    : Development_EtaleCohomology_TateTwists_GenConnPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T13:52:15.588367+00:00
-- url     : https://prove2.me/theorems/4feb107a-daa4-51b9-86d2-07dc12a475a9
-- title:
--   Gen Conn Pf
-- statement:
--   Definitions and structural lemmas for Gen Conn Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/GenConnPf.lean

import Definitions.hex_2f.hex_e8.Def_Development_EtaleCohomology_TateTwists_OfRingsLocalSectionsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
def LateralTheory.EtaleFoundations.twF_gen_inj : Prop :=
  ∀ (q : ℕ) [NeZero q] (B : Type) [CommRing B], Nontrivial B → ∀ (i : ℤ) (ζ : Prim q B),
    Function.Injective (fun c : ZMod q =>
      (c.val • (Submodule.Quotient.mk (Finsupp.single ζ 1) : (twF q i).obj (CommRingCat.of B)) :
        (twF q i).obj (CommRingCat.of B)))
def LateralTheory.EtaleFoundations.gen_conn_surj : Prop :=
  ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A], Nontrivial A → (∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) →
    ∀ (i : ℤ) (ζ : Prim q Γ(Spec (CommRingCat.of A), ⊤)), Function.Surjective (fun c : ZMod q => c.val • twGen i ζ)
namespace LateralTheory.EtaleFoundations.GenConn
end LateralTheory.EtaleFoundations.GenConn


