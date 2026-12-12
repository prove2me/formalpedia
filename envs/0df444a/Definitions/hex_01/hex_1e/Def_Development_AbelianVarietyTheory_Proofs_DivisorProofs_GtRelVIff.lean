-- Prove2me | Definitions.hex_01.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GtRelVIff
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GtRelVIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T08:59:48.925493+00:00
-- url     : https://prove2.me/theorems/011e2c9a-052e-5916-8bae-89e72689cbd9
-- title:
--   Gt Rel VIff
-- statement:
--   Definitions and structural lemmas for Gt Rel VIff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GtRelVIff.lean

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFacts
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory.Ex GlobalTheory.Mum.TensTor
noncomputable section
namespace GlobalTheory.Mum.TensRos
section Values
variable {F : Type} [Field F] {N N' : NumD F} {r : ℕ}
def PV (W : Matrix (Fin r) (Fin r) ℤ) (e : N'.X → Fin r → N.X) (χ' : N'.X) (vs : Fin r → N.Gt) : F :=
  ((∏ i, ∏ j, ((vs j).s (e χ' i) * (vs i).s (e χ' j) /
      (N.θ (N.c (e χ' j)) (vs j).b (N.c (e χ' i)) * N.θ (N.c (e χ' j)) (vs j).b (vs i).b *
        N.θ (N.c (e χ' i)) (vs i).b (N.c (e χ' j) * (vs j).b))) ^ W i j : Fˣ) : F)
end Values
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {r : ℕ} {W : Matrix (Fin r) (Fin r) ℤ}
  {F : Type} [Field F] [Algebra (FractionRing R) F] {N N' : NumD F}
def tensJ (T : Tens D D' W) (ν : NumOf D F N) (y : Sp F ⟶ D'.P.A.left) :
    (LB.LinComb D.P.L (tensφ T.pr) (tensε W)).ι :=
  fun k => ν.J (y ≫ tensφ T.pr k)
def RosVT (T : Tens D D' W) (ν : NumOf D F N) (ν' : NumOf D' F N') (f g : D'.P.A ⟶ D'.P.A) (ρ : N'.A → N'.A → F) :
    Prop :=
  ∃ u : LB.Gen (LB.LinComb (LB.LinComb D.P.L (tensφ T.pr) (tensε W)) (rosatiφ D'.P.A f g) rosatiε), u.IsGen ∧
    LB.Gen.Corr (LB.LinComb D.P.L (tensφ T.pr) (tensε W)) _ _ _ _
      (LB.pullGen (LB.LinComb D.P.L (tensφ T.pr) (tensε W)) _ _ u (zero2 D'.P.A))
      (LB.oneGen (LB.LinComb D.P.L (tensφ T.pr) (tensε W))) ∧
    ∀ b b', ρ b b' = vF u (lift (ν'.eA b) (ν'.eA b')).left (tensJ T ν)
end GlobalTheory.Mum.TensRos
end


