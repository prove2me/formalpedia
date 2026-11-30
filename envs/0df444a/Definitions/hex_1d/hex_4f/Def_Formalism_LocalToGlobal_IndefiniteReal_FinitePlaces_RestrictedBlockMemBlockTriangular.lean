-- Prove2me | Definitions.hex_1d.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_RestrictedBlockMemBlockTriangular
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_RestrictedBlockMemBlockTriangular
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:04:09.897319+00:00
-- url     : https://prove2.me/theorems/1d4f947a-8b80-41a2-a2f6-8ca2def21f1a
-- title:
--   Restricted Block Mem Block Triangular
-- statement:
--   Definitions and structural lemmas for Restricted Block Mem Block Triangular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/RestrictedBlockMemBlockTriangular.lean

import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Matrix NumberField IsDedekindDomain
open Formalism.IndefR.Datum (LowZero topL omegaG omegaQ omegaK)
namespace Formalism.IndefR.Fin.LevelGroupLemmas
section Mat
variable {κ : Type} [CommRing κ]
end Mat
section GlobalTheory
variable {κ : Type} [CommRing κ]
end GlobalTheory
section Omega
variable {D : D7}
def valG {a : ℕ} (L : LevDat D.host.E ℂ a) (χj : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ)
    (g : ∀ PP : ↥L.Pg, GL (Fin a) (kP PP.1)) : ℂ :=
  ((ext1 L.P.H L.P.chi (fun PP => upperLeftBlock L.hr (g PP)) : ℂˣ) : ℂ) *
    (∏ PP : ↥L.Pg, ∏ c ∈ Finset.range L.s,
      ((L.cg (c + 1) PP.1 (dBlk (blkOf L.r L.t) (c + 1) (g PP)) : ℂˣ) : ℂ)) *
    ∏ PP : ↥L.Pg, (((χj PP.1 (Matrix.GeneralLinearGroup.det (g PP))) : ℂˣ) : ℂ)⁻¹
end Omega
section Conj
variable {D : D7}
end Conj
section Q
variable {D : D7}
end Q
section Det
variable {κ : Type} [CommRing κ]
end Det
section Lev
open scoped TensorProduct
variable {D : D7}
def levUnit {n : ℕ} (L : LevDat D.host.E ℂ n) (x : ∀ PP : Pl D.host.E, GL (Fin n) (kP PP)) : ℂˣ :=
  ext1 L.P.H L.P.chi (fun PP : ↥L.Pg => upperLeftBlock L.hr (x PP.1)) *
    (∏ PP ∈ L.Pg, ∏ c ∈ Finset.range L.s, L.cg (c + 1) PP (dBlk (blkOf L.r L.t) (c + 1) (x PP))) *
    ∏ PP ∈ L.Q, L.xq PP (dBlk (blk2 L.r) 1 (x PP))
end Lev
section Laws
variable {D : D7}
end Laws
section Bridge
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end Bridge
end Formalism.IndefR.Fin.LevelGroupLemmas
end


