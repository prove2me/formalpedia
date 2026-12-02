-- Prove2me | Definitions.hex_7f.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeomPtGeomMap
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeomPtGeomMap
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T10:42:59.858537+00:00
-- url     : https://prove2.me/theorems/7fceb21d-8174-5910-bef9-b72ae5e1c1e5
-- title:
--   Geom Pt Geom Map
-- statement:
--   Definitions and structural lemmas for Geom Pt Geom Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeomPtGeomMap.lean

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
namespace GlobalTheory.CompanionTheory.FNatProof
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
def lcPull (H : RIn l) (r : Roots l) {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p) (n : ℕ) :
    Mor (probe H r (𝟭 (El N.P) ⋙ CategoryOfElements.π _) n).L (probe H r (𝟭 (El M.P) ⋙ CategoryOfElements.π _) n).L
      (RingHom.id ℤ) where
  G := elMap (pxMap (okToOC l K) u hu)
  τ _ := LinearMap.id
  nat _ _ := rfl
def lcM (hN : LcNat) (H : RIn l) (r : Roots l) (M : Model l K) (n : ℕ) :
    Mor (probe H r (𝟭 (El M.P) ⋙ CategoryOfElements.π _) n).L (modF (AcrEl M.P n)) (Int.castRingHom (Acris l)) :=
  lcMor hN H r (𝟭 (El M.P) ⋙ CategoryOfElements.π _) n
def gId (H : RIn l) (r : Roots l) {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p) (n : ℕ) (c : El M.P) :
    (probe H r (𝟭 (El M.P) ⋙ CategoryOfElements.π _) n).U c ⟶
      (probe H r (𝟭 (El N.P) ⋙ CategoryOfElements.π _) n).U ((lcPull H r u hu n).G.obj c) :=
  𝟙 (Spec (CommRingCat.of c.1.obj.Ug))
end GlobalTheory.CompanionTheory.FNatProof
end


