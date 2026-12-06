-- Prove2me | Definitions.hex_ec.hex_c9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfIsBlockEmb_fa78b752f488469b
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfIsBlockEmb_fa78b752f488469b
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:29:21.612044+00:00
-- url     : https://prove2.me/theorems/ecc910a1-cecc-541f-89ae-47f6be37ecab
-- title:
--   Injective Of Is Block Emb
-- statement:
--   Definitions and structural lemmas for Injective Of Is Block Emb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/InjectiveOfIsBlockEmb.lean

import Mathlib
import Definitions.hex_44.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeviBlockCentreFinite_d841507d59ef167d
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_6e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open Formalism.UG (cT)
open scoped TensorProduct
namespace GlobalTheory.StdPar.BlockCentreModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}
example : IsModuleTopology (AF F) (AF F ⊗[F] E) := ⟨rfl⟩
end GlobalTheory.StdPar.BlockCentreModel
end


