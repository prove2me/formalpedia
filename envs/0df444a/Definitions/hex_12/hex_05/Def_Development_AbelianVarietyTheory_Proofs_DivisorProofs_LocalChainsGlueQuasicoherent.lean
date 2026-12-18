-- Prove2me | Definitions.hex_12.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueQuasicoherent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueQuasicoherent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T00:29:46.642641+00:00
-- url     : https://prove2.me/theorems/120573fc-93ba-501e-9adf-66ee81911d03
-- title:
--   Local Chains Glue Quasicoherent
-- statement:
--   Definitions and structural lemmas for Local Chains Glue Quasicoherent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalChainsGlueQuasicoherent.lean

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_f6.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomOfBasis
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
namespace GlobalTheory.ChainDesc.SheafJ
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {Λ : Type} [CommRing Λ]
  {p h o : ℕ} {Lie Om : AM B Λ} {π : Γ(B.X, ⊤)} {γ : ℕ → Γ(B.X, ⊤)} {M : Λ →+* Matrix (Fin h) (Fin h) ℤ}
  {E : ℕ → B.X.Modules} {ι : ∀ n, E n ⟶ freeModule B.X (Fin h)} {Q : AM B Λ} {t : E 0 ⟶ Q.V}
def IsJ (ι : ∀ n, E n ⟶ freeModule B.X (Fin h)) (t : E 0 ⟶ Q.V) {W : B.X.Opens} (D : ChainOn p h o Lie Om π γ W)
    (φ : Γ(Lie.V, W) →ₗ[Γ(B.X, W)] Γ(Q.V, W)) : Prop :=
  ∀ (s : Γ(Lie.V, W)) (x : Γ(E 0, W)) (y : D.L 0), y.1 = crd (ι 0) W x → D.j s = Submodule.Quotient.mk y →
    φ s = t.app W x
end GlobalTheory.ChainDesc.SheafJ
end


