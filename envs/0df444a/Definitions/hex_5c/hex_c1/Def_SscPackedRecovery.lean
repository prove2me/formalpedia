-- Prove2me | Definitions.hex_5c.hex_c1.Def_SscPackedRecovery
-- name    : SscPackedRecovery
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:52.843355+00:00
-- url     : https://prove2.me/theorems/5cc1e476-d779-5873-ae60-ec9eea99163f
-- title:
--   Active grouping coordinates and changes of precision
-- statement:
--   Every active Hermite node chooses a legal packet coordinate. The scalar and vertex entry maps specify precisely the finite-ring data on which its child sums are evaluated.

import Definitions.hex_59.hex_ee.Def_SscPackedSample

namespace Ssc.D1

def activeShift {a : ℕ} (u : ℕ) (t : Grid a) : Prop := t≠0 ∧ gridLevel t<u

def nodeLayout {K : Type} {M a r u : ℕ} (place : Fin M → K × Fin (2^a))
    (symbols : Fin a → K → Fin r × Fin r) (ua : u≤a) (t : Grid a) (active : activeShift u t) :
    TileLayout K M a r :=
  let i : Fin a := ⟨gridLevel t,active.2.trans_le ua⟩
  ⟨place,symbols i,i⟩

noncomputable def scalarToSample (f : Polynomial ℤ) (ell v : ℕ) : dyadicIntegers →+* modularTower f ell v :=
  (algebraMap (ZMod (2^v)) (modularTower f ell v)).comp (residueHom v)

def reduceEntry {U V : Type} [CommRing U] [CommRing V] {m : ℕ} (reduce : U →+* V)
    (entry : Fin m → List Bool → U) : Fin m → List Bool → V := fun k bits => reduce (entry k bits)

end Ssc.D1


