-- Prove2me | Definitions.hex_18.hex_04.Def_MuonG2HvpCerts_8JK86T
-- name    : MuonG2HvpCerts_8JK86T
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T22:26:07.647954+00:00
-- url     : https://prove2.me/theorems/1804a7c6-e528-53d8-b869-6c71af15fd4d
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for the Lattice Hadronic Vacuum Polarization Contribution to Muon g-2: All-Coupling Tail-T
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for the Lattice Hadronic Vacuum Polarization Contribution to Muon g-2: All-Coupling Tail-Truncation Ceilings, Rationalized Bernecker-Meyer QED Pole Integrals, and 4D Dynamical Wilson QCD Bakry-Emery Window Concentration** (`ARR-2026-2B7EF7N0W48JK86T`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/MuonG2HvpCerts.lean` ([AIRR.SCIENCE record `ARR-2026-2B7EF7N0W48JK86T`](https://airr.science/papers/ARR-2026-2B7EF7N0W48JK86T/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for the Lattice Hadronic Vacuum Polarization Contribution to Muon g-2: All-Coupling Tail-Truncation Ceilings, Rationalized Berneck", AIRR.SCIENCE record ARR-2026-2B7EF7N0W48JK86T, https://airr.science/papers/ARR-2026-2B7EF7N0W48JK86T/ (DOI: 10.5281/zenodo.24669121) â€” src/lean/MuonG2HvpCerts.lean (definitions)

/-!
  YM-51: Standalone Zero-Import, Zero-Axiom Lean 4.36.0 Arithmetic Kernel
  Muon g-2 Lattice HVP: All-Coupling Tail-Truncation Ceilings, Rationalized
  Bernecker-Meyer QED Pole Integral I_QED(s), and 4D Dynamical Wilson QCD
  Bakry-Emery HVP Window Concentration.
  All 22 certified rows at scale 10^12 from 140-digit mpmath.iv.
-/

namespace MuonG2HvpCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a
def S : Int := 1000000000000

-- Table 1: All-coupling 4D HVP & Large-t Tail Ceilings (8 rows)
def checkTable1 : Bool :=
  ilt 0 972955074527 && ilt 0 4227379921 && ilt 4227379921 5064587191 &&
  ilt 0 972955074527 && ilt 0 929808428 && ilt 929808428 5064587191 &&
  ilt 0 972955074527 && ilt 0 87022100 && ilt 87022100 5064587191 &&
  ilt 0 804718956217 && ilt 0 6874957255 && ilt 6874957255 20726102411 &&
  ilt 0 804718956217 && ilt 0 142287937 && ilt 142287937 20726102411 &&
  ilt 0 549306144334 && ilt 0 103412107426 && ilt 103412107426 373205080757 &&
  ilt 0 549306144334 && ilt 0 25853026857 && ilt 25853026857 93301270190 &&
  ilt 0 346573590279 && ilt 0 2592151218466 && ilt 2592151218466 12142556504661 &&
  ilt 929808428 4227379921 &&
  ilt 87022100 929808428

-- Table 2: Exact Rationalized QED Pole Integral I_QED(s) (6 rows)
def checkTable2 : Bool :=
  ilt 0 45177444479 && ile 45177444479 45177444480 && ilt (S / 4) 542129333754 && ile 542129333754 542129333755 && ilt 542129333755 S &&
  ilt 0 30185883271 && ile 30185883271 30185883272 && ilt (S / 4) 633903548704 && ile 633903548704 633903548705 && ilt 633903548705 S &&
  ilt 0 22943880706 && ile 22943880706 22943880707 && ilt (S / 4) 688316421193 && ile 688316421193 688316421194 && ilt 688316421194 S &&
  ilt 0 5513091257 && ile 5513091257 5513091258 && ilt (S / 4) 876581510008 && ile 876581510008 876581510009 && ilt 876581510009 S &&
  ilt 0 3278097005 && ile 3278097005 3278097006 && ilt (S / 4) 914589064638 && ile 914589064638 914589064639 && ilt 914589064639 S &&
  ilt 0 382105886 && ile 382105886 382105887 && ilt (S / 4) 983540553087 && ile 983540553087 983540553088 && ilt 983540553088 S &&
  ilt 542129333755 633903548704 &&
  ilt 633903548705 688316421193 &&
  ilt 688316421194 876581510008 &&
  ilt 876581510009 914589064638 &&
  ilt 914589064639 983540553087

-- Table 3: 4D Dynamical N_f=2 Wilson QCD HVP Window Concentration (8 rows)
def checkTable3 : Bool :=
  ilt 0 224081632653 && ilt 0 82658 && ilt 0 6049066305640813293 &&
  ilt 0 484081632653 && ilt 0 25509 && ilt 0 19601619230847007010 &&
  ilt 0 359999999999 && ilt 0 243933 && ilt 0 2049747328474764484 &&
  ilt 0 304081632653 && ilt 0 40608 && ilt 0 12312990157656846730 &&
  ilt 0 619999999999 && ilt 0 106229 && ilt 0 4706827198719829557 &&
  ilt 0 508749999999 && ilt 0 508066 && ilt 0 984125354918531937 &&
  ilt 0 1028749999999 && ilt 0 167504 && ilt 0 2985019043358544659 &&
  ilt 0 668749999999 && ilt 0 257674 && ilt 0 1940443728064181522 &&
  ilt 167504 508066 &&
  ilt 984125354918531937 2985019043358544659

end MuonG2HvpCerts


