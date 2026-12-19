-- Prove2me | solution 1 for cert246Data.left_rows_checked
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:58:36.617622+00:00
-- url     : https://prove2.me/submissions/b1b3b20b-f2dc-47b8-b34a-ce99d2ade639

import Definitions.hex_60.hex_6c.Def_PG246_LeftSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps.Gap246
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
private theorem check0 : CertLhsRowCorrect 0 := by exact Eq.refl true
private theorem check1 : CertLhsRowCorrect 1 := by exact Eq.refl true
private theorem check2 : CertLhsRowCorrect 2 := by exact Eq.refl true
private theorem check3 : CertLhsRowCorrect 3 := by exact Eq.refl true
private theorem check4 : CertLhsRowCorrect 4 := by exact Eq.refl true
private theorem check5 : CertLhsRowCorrect 5 := by exact Eq.refl true
private theorem check6 : CertLhsRowCorrect 6 := by exact Eq.refl true
private theorem check7 : CertLhsRowCorrect 7 := by exact Eq.refl true
private theorem check8 : CertLhsRowCorrect 8 := by exact Eq.refl true
private theorem check9 : CertLhsRowCorrect 9 := by exact Eq.refl true
private theorem check10 : CertLhsRowCorrect 10 := by exact Eq.refl true
private theorem check11 : CertLhsRowCorrect 11 := by exact Eq.refl true
private theorem check12 : CertLhsRowCorrect 12 := by exact Eq.refl true
private theorem check13 : CertLhsRowCorrect 13 := by exact Eq.refl true
private theorem check14 : CertLhsRowCorrect 14 := by exact Eq.refl true
private theorem check15 : CertLhsRowCorrect 15 := by exact Eq.refl true
private theorem check16 : CertLhsRowCorrect 16 := by exact Eq.refl true
private theorem check17 : CertLhsRowCorrect 17 := by exact Eq.refl true
private theorem check18 : CertLhsRowCorrect 18 := by exact Eq.refl true
private theorem check19 : CertLhsRowCorrect 19 := by exact Eq.refl true
private theorem check20 : CertLhsRowCorrect 20 := by exact Eq.refl true
private theorem check21 : CertLhsRowCorrect 21 := by exact Eq.refl true
private theorem check22 : CertLhsRowCorrect 22 := by exact Eq.refl true
private theorem check23 : CertLhsRowCorrect 23 := by exact Eq.refl true
private theorem check24 : CertLhsRowCorrect 24 := by exact Eq.refl true
private theorem check25 : CertLhsRowCorrect 25 := by exact Eq.refl true
private theorem check26 : CertLhsRowCorrect 26 := by exact Eq.refl true
private theorem check27 : CertLhsRowCorrect 27 := by exact Eq.refl true
private theorem check28 : CertLhsRowCorrect 28 := by exact Eq.refl true
private theorem check29 : CertLhsRowCorrect 29 := by exact Eq.refl true
private theorem check30 : CertLhsRowCorrect 30 := by exact Eq.refl true
private theorem check31 : CertLhsRowCorrect 31 := by exact Eq.refl true
private theorem check32 : CertLhsRowCorrect 32 := by exact Eq.refl true
private theorem check33 : CertLhsRowCorrect 33 := by exact Eq.refl true
private theorem check34 : CertLhsRowCorrect 34 := by exact Eq.refl true
private theorem check35 : CertLhsRowCorrect 35 := by exact Eq.refl true
private theorem check36 : CertLhsRowCorrect 36 := by exact Eq.refl true
private theorem check37 : CertLhsRowCorrect 37 := by exact Eq.refl true
private theorem check38 : CertLhsRowCorrect 38 := by exact Eq.refl true
private theorem check39 : CertLhsRowCorrect 39 := by exact Eq.refl true
private theorem check40 : CertLhsRowCorrect 40 := by exact Eq.refl true
private theorem check41 : CertLhsRowCorrect 41 := by exact Eq.refl true
private theorem check42 : CertLhsRowCorrect 42 := by exact Eq.refl true
private theorem check43 : CertLhsRowCorrect 43 := by exact Eq.refl true
private theorem check44 : CertLhsRowCorrect 44 := by exact Eq.refl true
private theorem check45 : CertLhsRowCorrect 45 := by exact Eq.refl true
private theorem check46 : CertLhsRowCorrect 46 := by exact Eq.refl true
private theorem check47 : CertLhsRowCorrect 47 := by exact Eq.refl true
private theorem check48 : CertLhsRowCorrect 48 := by exact Eq.refl true
private theorem check49 : CertLhsRowCorrect 49 := by exact Eq.refl true
private theorem check50 : CertLhsRowCorrect 50 := by exact Eq.refl true
private theorem check51 : CertLhsRowCorrect 51 := by exact Eq.refl true
private theorem check52 : CertLhsRowCorrect 52 := by exact Eq.refl true
private theorem check53 : CertLhsRowCorrect 53 := by exact Eq.refl true
private theorem check54 : CertLhsRowCorrect 54 := by exact Eq.refl true
private theorem check55 : CertLhsRowCorrect 55 := by exact Eq.refl true
private theorem check56 : CertLhsRowCorrect 56 := by exact Eq.refl true
private theorem check57 : CertLhsRowCorrect 57 := by exact Eq.refl true
private theorem check58 : CertLhsRowCorrect 58 := by exact Eq.refl true
private theorem check59 : CertLhsRowCorrect 59 := by exact Eq.refl true
private theorem check60 : CertLhsRowCorrect 60 := by exact Eq.refl true
private theorem check61 : CertLhsRowCorrect 61 := by exact Eq.refl true
private theorem check62 : CertLhsRowCorrect 62 := by exact Eq.refl true
private theorem check63 : CertLhsRowCorrect 63 := by exact Eq.refl true
private theorem check64 : CertLhsRowCorrect 64 := by exact Eq.refl true
private theorem check65 : CertLhsRowCorrect 65 := by exact Eq.refl true
private theorem check66 : CertLhsRowCorrect 66 := by exact Eq.refl true
private theorem check67 : CertLhsRowCorrect 67 := by exact Eq.refl true
private theorem check68 : CertLhsRowCorrect 68 := by exact Eq.refl true
private theorem check69 : CertLhsRowCorrect 69 := by exact Eq.refl true
private theorem check70 : CertLhsRowCorrect 70 := by exact Eq.refl true
private theorem check71 : CertLhsRowCorrect 71 := by exact Eq.refl true
private theorem check72 : CertLhsRowCorrect 72 := by exact Eq.refl true
private theorem check73 : CertLhsRowCorrect 73 := by exact Eq.refl true
private theorem check74 : CertLhsRowCorrect 74 := by exact Eq.refl true
private theorem check75 : CertLhsRowCorrect 75 := by exact Eq.refl true
private theorem check76 : CertLhsRowCorrect 76 := by exact Eq.refl true
private theorem check77 : CertLhsRowCorrect 77 := by exact Eq.refl true
private theorem check78 : CertLhsRowCorrect 78 := by exact Eq.refl true
private theorem check79 : CertLhsRowCorrect 79 := by exact Eq.refl true
private theorem check80 : CertLhsRowCorrect 80 := by exact Eq.refl true
private theorem check81 : CertLhsRowCorrect 81 := by exact Eq.refl true
private theorem check82 : CertLhsRowCorrect 82 := by exact Eq.refl true
private theorem check83 : CertLhsRowCorrect 83 := by exact Eq.refl true
private theorem check84 : CertLhsRowCorrect 84 := by exact Eq.refl true
private theorem check85 : CertLhsRowCorrect 85 := by exact Eq.refl true
private theorem check86 : CertLhsRowCorrect 86 := by exact Eq.refl true
private theorem check87 : CertLhsRowCorrect 87 := by exact Eq.refl true
private theorem check88 : CertLhsRowCorrect 88 := by exact Eq.refl true
private theorem check89 : CertLhsRowCorrect 89 := by exact Eq.refl true
private theorem check90 : CertLhsRowCorrect 90 := by exact Eq.refl true
private theorem check91 : CertLhsRowCorrect 91 := by exact Eq.refl true
private theorem check92 : CertLhsRowCorrect 92 := by exact Eq.refl true
private theorem check93 : CertLhsRowCorrect 93 := by exact Eq.refl true
private theorem check94 : CertLhsRowCorrect 94 := by exact Eq.refl true
private theorem check95 : CertLhsRowCorrect 95 := by exact Eq.refl true
private theorem check96 : CertLhsRowCorrect 96 := by exact Eq.refl true
private theorem check97 : CertLhsRowCorrect 97 := by exact Eq.refl true
private theorem check98 : CertLhsRowCorrect 98 := by exact Eq.refl true
private theorem check99 : CertLhsRowCorrect 99 := by exact Eq.refl true
private theorem check100 : CertLhsRowCorrect 100 := by exact Eq.refl true
private theorem check101 : CertLhsRowCorrect 101 := by exact Eq.refl true
private theorem check102 : CertLhsRowCorrect 102 := by exact Eq.refl true
private theorem check103 : CertLhsRowCorrect 103 := by exact Eq.refl true
private theorem check104 : CertLhsRowCorrect 104 := by exact Eq.refl true
private theorem check105 : CertLhsRowCorrect 105 := by exact Eq.refl true
private theorem check106 : CertLhsRowCorrect 106 := by exact Eq.refl true
private theorem check107 : CertLhsRowCorrect 107 := by exact Eq.refl true
private theorem check108 : CertLhsRowCorrect 108 := by exact Eq.refl true
private theorem check109 : CertLhsRowCorrect 109 := by exact Eq.refl true
private theorem check110 : CertLhsRowCorrect 110 := by exact Eq.refl true
private theorem check111 : CertLhsRowCorrect 111 := by exact Eq.refl true
private theorem check112 : CertLhsRowCorrect 112 := by exact Eq.refl true
private theorem check113 : CertLhsRowCorrect 113 := by exact Eq.refl true
private theorem check114 : CertLhsRowCorrect 114 := by exact Eq.refl true
private theorem check115 : CertLhsRowCorrect 115 := by exact Eq.refl true
private theorem check116 : CertLhsRowCorrect 116 := by exact Eq.refl true
private theorem check117 : CertLhsRowCorrect 117 := by exact Eq.refl true
private theorem check118 : CertLhsRowCorrect 118 := by exact Eq.refl true
private theorem check119 : CertLhsRowCorrect 119 := by exact Eq.refl true
private theorem check120 : CertLhsRowCorrect 120 := by exact Eq.refl true
private theorem check121 : CertLhsRowCorrect 121 := by exact Eq.refl true
private theorem check122 : CertLhsRowCorrect 122 := by exact Eq.refl true
private theorem check123 : CertLhsRowCorrect 123 := by exact Eq.refl true
private theorem check124 : CertLhsRowCorrect 124 := by exact Eq.refl true
private theorem check125 : CertLhsRowCorrect 125 := by exact Eq.refl true
private theorem check126 : CertLhsRowCorrect 126 := by exact Eq.refl true
private theorem check127 : CertLhsRowCorrect 127 := by exact Eq.refl true
private theorem check128 : CertLhsRowCorrect 128 := by exact Eq.refl true
private theorem check129 : CertLhsRowCorrect 129 := by exact Eq.refl true
private theorem check130 : CertLhsRowCorrect 130 := by exact Eq.refl true
private theorem check131 : CertLhsRowCorrect 131 := by exact Eq.refl true
private theorem check132 : CertLhsRowCorrect 132 := by exact Eq.refl true
private theorem check133 : CertLhsRowCorrect 133 := by exact Eq.refl true
private theorem check134 : CertLhsRowCorrect 134 := by exact Eq.refl true
private theorem check135 : CertLhsRowCorrect 135 := by exact Eq.refl true
private theorem check136 : CertLhsRowCorrect 136 := by exact Eq.refl true
private theorem check137 : CertLhsRowCorrect 137 := by exact Eq.refl true
theorem solution (i : ℕ) (hi : i < 138) : CertLhsRowCorrect i := by
  interval_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
  · exact check56
  · exact check57
  · exact check58
  · exact check59
  · exact check60
  · exact check61
  · exact check62
  · exact check63
  · exact check64
  · exact check65
  · exact check66
  · exact check67
  · exact check68
  · exact check69
  · exact check70
  · exact check71
  · exact check72
  · exact check73
  · exact check74
  · exact check75
  · exact check76
  · exact check77
  · exact check78
  · exact check79
  · exact check80
  · exact check81
  · exact check82
  · exact check83
  · exact check84
  · exact check85
  · exact check86
  · exact check87
  · exact check88
  · exact check89
  · exact check90
  · exact check91
  · exact check92
  · exact check93
  · exact check94
  · exact check95
  · exact check96
  · exact check97
  · exact check98
  · exact check99
  · exact check100
  · exact check101
  · exact check102
  · exact check103
  · exact check104
  · exact check105
  · exact check106
  · exact check107
  · exact check108
  · exact check109
  · exact check110
  · exact check111
  · exact check112
  · exact check113
  · exact check114
  · exact check115
  · exact check116
  · exact check117
  · exact check118
  · exact check119
  · exact check120
  · exact check121
  · exact check122
  · exact check123
  · exact check124
  · exact check125
  · exact check126
  · exact check127
  · exact check128
  · exact check129
  · exact check130
  · exact check131
  · exact check132
  · exact check133
  · exact check134
  · exact check135
  · exact check136
  · exact check137
