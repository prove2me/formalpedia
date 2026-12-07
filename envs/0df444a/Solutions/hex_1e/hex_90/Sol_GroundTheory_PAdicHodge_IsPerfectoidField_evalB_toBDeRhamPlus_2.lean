-- Prove2me | solution 2 for GroundTheory.PAdicHodge.IsPerfectoidField.evalB_toBDeRhamPlus
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:38:57.274032+00:00
-- url     : https://prove2.me/submissions/d6a8e570-a094-476a-a2e1-face2c872eed

import Mathlib
import Definitions.hex_9a.hex_c1.Def_GroundTheory_PAdicHodge_ThetaPlus
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.IsPerfectoidField
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
local notation "𝒪" => normInteger K
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger K) p)
local notation "𝔸" => Localization.Away (p : WittVector p (PreTilt (normInteger K) p))
local notation "𝔹" => BDeRhamPlus (normInteger K) p
local notation "J" => RingHom.ker (fontaineThetaInvertP (normInteger K) p)
omit [CharZero K]
theorem solution (n : ℕ) (a : 𝔸) :
    evalB K p n (toBDeRhamPlus 𝒪 p a) = Ideal.Quotient.mk (J ^ n) a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
