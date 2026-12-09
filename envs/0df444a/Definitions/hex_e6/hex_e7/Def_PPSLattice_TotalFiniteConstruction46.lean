-- Prove2me | Definitions.hex_e6.hex_e7.Def_PPSLattice_TotalFiniteConstruction46
-- name    : PPSLattice_TotalFiniteConstruction46
-- status  : Definition
-- author  : @studer
-- created : 2026-12-09T00:48:58.491514+00:00
-- url     : https://prove2.me/theorems/e6e728b4-a31f-55f6-bf1d-820bf5b578e7
-- title:
--   The total finite-coin PPS Construction 4.6
-- statement:
--   The finite PPS construction with deterministic extensions at the zero parameter values, so that the original finite laws on the positive domain fit the mission’s all-input efficiency contract.
-- source:
--   Construction 4.6 in Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_f2.hex_21.Def_PPSLattice_ActualFiniteConstruction46
import Definitions.hex_f7.hex_b2.Def_PPSLattice_encSet
open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

abbrev KGenInput := ℕ × ℕ × Str × Str × Finset ℕ

def kgenInputCode (a : KGenInput) : Str :=
  BeyondDS.tup [encNat a.1,encBin a.2.1,a.2.2.1,a.2.2.2.1,encSet a.2.2.2.2]

/-- On nonempty populations this is the original key-generation law. The zero-population
extension has no authorized recipients and uses a fixed empty key. -/
noncomputable def construction46FiniteKGen
    (P : Params) (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb) (a : KGenInput) : PMF Str :=
  if a.2.1 = 0 then PMF.pure [] else
    (construction46 P K sC H F G).kgen a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2

abbrev DecodeInput := ℕ × ℕ × Str × Finset ℕ × Str × ℕ × Str

def decoderInputCode (a : DecodeInput) : Str :=
  BeyondDS.tup [encNat a.1,encBin a.2.1,a.2.2.1,encSet a.2.2.2.1,a.2.2.2.2.1,
    encBin a.2.2.2.2.2.1,a.2.2.2.2.2.2]

/-- The original decoder on positive populations, with an empty-population refusal. -/
noncomputable def construction46FiniteDecode
    (P : Params) (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb) (a : DecodeInput) : Option Str :=
  if a.2.1 = 0 then none else
    (construction46 P K sC H F G).decode a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
      a.2.2.2.2.2.1 a.2.2.2.2.2.2

noncomputable def totalFiniteConstruction46 (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb) : PPS :=
  let source := finiteConstruction46 P K sC H F G
  { source with
    mskgen := fun lam N crs => if lam=0 ∨ N=0 then PMF.pure [] else source.mskgen lam N crs
    pkEnc := fun lam N crs i => if lam=0 ∨ N=0 then PMF.pure [] else source.pkEnc lam N crs i
    kgen := fun lam N crs msk S => construction46FiniteKGen P K sC H F G (lam,N,crs,msk,S)
    decode := fun lam N crs S sk i ct => construction46FiniteDecode P K sC H F G (lam,N,crs,S,sk,i,ct) }
end PPSLattice.FiniteCoins


